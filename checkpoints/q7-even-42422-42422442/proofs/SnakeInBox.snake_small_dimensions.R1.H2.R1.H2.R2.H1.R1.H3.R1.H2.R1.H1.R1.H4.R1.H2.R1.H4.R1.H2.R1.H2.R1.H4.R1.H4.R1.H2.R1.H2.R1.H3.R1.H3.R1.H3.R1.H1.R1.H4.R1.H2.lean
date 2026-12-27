import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s23474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426192) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 1144052852273938510) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 6493992582353198022670) (lf 59928820162573) (lf 59928820162573)) (lf 2089211)) (node (node (lf 1155085) (lf 8264916051025648255006) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 882790748645785614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 8560027923010472411158) (lf 7986667591) (lf 7986667591)) (lf 3473695)) (node (node (lf 10537312389) (lf 123156845821996) (lf 10537312389) (lf 10537312389)) (node (lf 1564861) (lf 936856485035114564) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 891813885987192870) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 1843393) (lf 1008906378532208694) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 6789194527430081380360) (lf 680003) (lf 680003)) (lf 139104127393965) (lf 1008905279020490804))) (node (node (node (lf 4630683653) (lf 14227767312) (lf 4630683653) (lf 4630683653)) (node (lf 91277957880799342247591950) (lf 138555109113976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117504253868195217548) (lf 8560117990604973473806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523849849)) (node (node (lf 918828892453707914) (lf 8265006123018195828766) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 792718756635082774) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 8560181045397803286550) (lf 6510272585) (lf 6510272585)) (lf 3457327)) (node (node (lf 10671546503) (lf 109962840309806) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 1062963871671484496) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 7305739412282139934768) (lf 15101321375) (lf 15101321375)) (lf 3211639)) (node (node (lf 30239724199943) (lf 1008911876090347584) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 8560172030501967134728) (lf 47834058006599) (lf 47834058006599)) (lf 139104933028053) (lf 117653516173379))) (node (node (node (lf 2617319431) (lf 9150359765465805717532) (lf 2617319431) (lf 2617319431)) (node (lf 26941189365777) (lf 828737106481709064) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412305) (lf 8559964871516177481748) (lf 53331750412305) (lf 53331750412305)) (lf 3326211)) (node (node (lf 95668115988618) (lf 123155906297886) (lf 95668115988618) (lf 95668115988618)) (node (lf 1107986675685277846) (lf 1044925283906158628) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1007699) (lf 8707655926492527198244) (lf 1007699) (lf 1007699)) (lf 3506497)) (node (node (lf 237595) (lf 7822239241346715402292) (lf 237595) (lf 237595)) (node (lf 9298023808193998979228) (lf 639585916427550728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908933) (lf 8560172056890246201400) (lf 1908933) (lf 1908933)) (lf 3211649)) (node (node (lf 3825508361) (lf 7822338331533634011208) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 9003074032256896827400) (lf 57729796874309) (lf 57729796874309)) (lf 140204444672183) (lf 10469212176))) (node (node (node (lf 1140924423) (lf 112160655638556) (lf 1140924423) (lf 1140924423)) (node (lf 3691405331) (lf 85221546704908) (lf 3691405331) (lf 3691405331)) (node (lf 5704933445) (lf 7305739396888977145876) (lf 5704933445) (lf 5704933445)) (lf 3358995)) (node (node (lf 10035389090457605734408) (lf 7896071249239915102252) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953526455) (lf 828759098861748272) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 8560226089090658467876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359055)) (node (node (lf 8117414155484147122316) (lf 9298167918430513791028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 6493992579054663139336) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 8781541999571487998020) (lf 1908841) (lf 1908841)) (lf 10469531676)) (node (node (lf 59926403964941) (lf 116561923440716) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 7674638245168773726220) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 991289) (lf 95662746484752)))) (node (node (node (node (lf 1204357) (lf 1008916274136809488) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 136353669906516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 792711602964316174) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1139548161054703836)) (node (node (lf 42333143965709) (lf 7084333437505344225310) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 1130485979774369812) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 1044917583901671446) (lf 135804116164807) (lf 135804116164807)) (lf 3260709)) (node (node (lf 14295408773) (lf 138550008840236) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 1062957274601717828) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 1098979471933243430) (lf 16980353181) (lf 16980353181)) (lf 3178857)) (node (node (lf 352291) (lf 117659958689846) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 8560081958509419560968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438094895) (lf 963870381587324982))) (node (node (node (lf 11074084997) (lf 16912449552) (lf 11074084997) (lf 11074084997)) (node (lf 131404458762415) (lf 1130480481410842632) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 8560172033800502018062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523817025)) (node (node (lf 17043571204107) (lf 918821190637289502) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 1130531059885998102) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967253) (lf 828752495148056612) (lf 8120967253) (lf 8120967253)) (lf 3424565)) (node (node (lf 14429642887) (lf 1008901980485697582) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 1130533264412213352) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 9002839867066505691184) (lf 1843297) (lf 1843297)) (lf 3342711)) (node (node (lf 3825524773) (lf 116561118134336) (lf 3825524773) (lf 3825524773)) (node (lf 14362935495) (lf 9076680864566774104072) (lf 14362935495) (lf 14362935495)) (lf 136905641074869) (lf 139646433083459))) (node (node (node (lf 4764852231) (lf 98966515908636) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 891797947497889800) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 7674584206371291693076) (lf 123709085556937) (lf 123709085556937)) (lf 3514795)) (node (node (lf 44531361898509) (lf 138549069316126) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 138000520839206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 7305739405685070168100) (lf 1810635) (lf 1810635)) (lf 3227973)) (node (node (lf 1286299) (lf 105565196386356) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 7674485120582419595272) (lf 4362592287) (lf 4362592287)) (node (lf 1941669) (lf 8707755016679445807160) (lf 1941669) (lf 1941669)) (lf 100060054863888)) (node (node (lf 7046897713) (lf 9150539933640156676168) (lf 7046897713) (lf 7046897713)) (node (lf 5436416009) (lf 7674485122781442850828) (lf 5436416009) (lf 5436416009)) (lf 139654621749430) (lf 1134993975837704208))) (node (node (node (lf 9740205138888510980100) (lf 8265096193911231774748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 882790748511567884) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 7305793440084505690132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3277079)) (node (node (lf 14161191059) (lf 7822320301741961707564) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 1130512369932877872) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 9076734923155465437220) (lf 8389402717) (lf 8389402717)) (lf 3424597)) (node (node (lf 10551960982613777399830) (lf 139650057355316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 8560027915313891016712) (lf 17114325167) (lf 17114325167)) (node (lf 16644907208) (lf 9003074065242245660740) (lf 16644907208) (lf 16644907208)) (lf 10603749406)) (node (node (lf 59926403915789) (lf 136353133035596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 8560117989505461846028) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 136905775456441) (lf 900818886352863248)))) (node (node (node (node (lf 80273610948740) (lf 13690830864) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709974640019669132) (lf 136353804124246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1044913185855160334) (lf 114912724082885) (lf 114912724082885)) (lf 9335178535360133824700)) (node (node (lf 95118293049483) (lf 9150368773764572102686) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 1130512368053829652) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 7674638250666331865110) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309863)) (node (node (lf 1237015) (lf 7896026214343152943150) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1130537660042870852) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1071964470836232230) (lf 8523620447) (lf 8523620447)) (lf 3195245)) (node (node (lf 3557072901) (lf 9371954895824997842998) (lf 3557072901) (lf 3557072901)) (node (lf 117111747322053) (lf 7231952413996934955016) (lf 117111747322053) (lf 117111747322053)) (lf 7986913395) (lf 954868679756505152))) (node (node (node (lf 13221601413) (lf 7822131141761518780444) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176731410602) (lf 1130493675550572552) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 100948774286038799349235726) (lf 9076689875064563744782) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389402689)) (node (node (lf 43432789811215) (lf 963857187447881758) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730988573316399126) (lf 90170355662884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248956272724) (lf 1044925280483065892) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3391803)) (node (node (lf 1237129) (lf 9298113871936450363438) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 1130537662727225452) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 9002893910262034235440) (lf 123709958095056) (lf 123709958095056)) (lf 3375485)) (node (node (lf 3288653833) (lf 9150548936441364922432) (lf 3288653833) (lf 3288653833)) (node (lf 1646665) (lf 8781541966586139164680) (lf 1646665) (lf 1646665)) (lf 1135043461982617780) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 8265006121918684200988) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 1044920334828765192) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097864) (lf 891794094777745428) (lf 15034097864) (lf 15034097864)) (lf 3326217)) (node (node (lf 26939175837705) (lf 95669054717996) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 138001997414438) (lf 8120639543) (lf 8120639543)) (node (lf 1827019) (lf 9002839860469435924516) (lf 1827019) (lf 1827019)) (lf 3162439)) (node (node (lf 1286173) (lf 954862082686828596) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 8559955857719852957704) (lf 8523341879) (lf 8523341879)) (node (lf 1099008067021340836) (lf 9002947957855609290808) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 5235040272)) (node (node (lf 3154485291) (lf 136352864600136) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 6789140486433576091660) (lf 110514274869385) (lf 110514274869385)) (lf 2039929) (lf 900814488306286608))) (node (node (node (lf 1006739467) (lf 123155772080156) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1044920335097200652) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 9002947938064399990804) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3391773)) (node (node (lf 1220629) (lf 8265060173910305767468) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1130511270958104632) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 9076861023945032040484) (lf 6241820701) (lf 6241820701)) (lf 3277145)) (node (node (lf 12819095695) (lf 105565330604086) (lf 12819095695) (lf 12819095695)) (node (lf 11806208975238779568176) (lf 828737101985267720) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68726792478797) (lf 9003056057440805912656) (lf 68726792478797) (lf 68726792478797)) (lf 11543273516)) (node (node (lf 90673421238059478307651596) (lf 9372081008709192351820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13691871370) (lf 7674728317161321299980) (lf 13691871370) (lf 13691871370)) (lf 136905708437688) (lf 1116991671687872528)))) (node (node (node (node (lf 4630585349) (lf 638992) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 138553498501216) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 8560081961807954444302) (lf 130306155323589) (lf 130306155323589)) (lf 1148555360443678942)) (node (node (lf 112711552966797) (lf 7896026205547059920926) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 1062934734143586324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 8560117995003019984918) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440941)) (node (node (lf 10256777044239291965446) (lf 8265006131814288850990) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 1130533262130511942) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 1099005860212703270) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 12148121765) (lf 8265042170506912530496) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 8707691939896383438856) (lf 14295867589) (lf 14295867589)) (lf 68727329169461) (lf 13422362691))) (node (node (node (lf 7231862348606289805445) (lf 9371657643955939688476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260750) (lf 792718755695558664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 9003083042754686468110) (lf 53331750412365) (lf 53331750412365)) (lf 3195139)) (node (node (lf 96217938911371) (lf 1144001175227056158) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418967) (lf 828752501791981604) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 7231916400593078714404) (lf 778333) (lf 778333)) (lf 3375425)) (node (node (lf 1515669) (lf 9298167915131978907694) (lf 1515669) (lf 1515669)) (node (lf 16980091061) (lf 6789032397843495747592) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 8560226095687728234544) (lf 942147) (lf 942147)) (lf 3539325)) (node (node (lf 7046750217) (lf 138551351017536) (lf 7046750217) (lf 7046750217)) (node (lf 5436416071) (lf 8707908112678497615880) (lf 5436416071) (lf 5436416071)) (lf 69826975031351) (lf 17046683715))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (node (lf 12886352046) (lf 1130534357481406472) (lf 12886352046) (lf 12886352046)) (node (lf 14295916691) (lf 6789194534027151147028) (lf 14295916691) (lf 14295916691)) (lf 3408145)) (node (node (lf 10035244958226898321416) (lf 9150395803058917769260) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120705081) (lf 129752774836262) (lf 8120705081) (lf 8120705081)) (node (lf 2056403) (lf 9002893903664964468772) (lf 2056403) (lf 2056403)) (lf 3375437)) (node (node (lf 10478164998020038606860) (lf 116560312827956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 6789077433839769534472) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 9076861034940148318264) (lf 7449927719) (lf 7449927719)) (lf 139646432993296)) (node (node (lf 11611234443) (lf 13690847308) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 882782497342275596) (lf 128107132035269) (lf 128107132035269)) (lf 8121131113) (lf 1116987273641295888))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 85221680922638) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 6493992586751244533782) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 10182981046450943836164) (lf 8265096202707324796972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516139) (lf 1130531062167699512) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 936845484885409830) (lf 15101305045) (lf 15101305045)) (lf 3391835)) (node (node (lf 1843359) (lf 109963377180726) (lf 1843359) (lf 1843359)) (node (lf 869299194305118384) (lf 1044909887320277000) (lf 869299194305118384) (lf 869299194305118384)) (lf 1639370194860736556) (lf 11677491246)) (node (node (lf 130304007577771) (lf 15033172046) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 666610812726706190) (lf 59928551710789) (lf 59928551710789)) (lf 1040507) (lf 963870381587218448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116998268757737488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 117661971955796) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468997) (lf 6789140487533087719438) (lf 59929625468997) (lf 59929625468997)) (lf 2072701)) (node (node (lf 15944059559947) (lf 94568603549726) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025196665124454420) (lf 1044920335231418382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839052823) (lf 9076536757075279380502) (lf 5839052823) (lf 5839052823)) (lf 3490079)) (node (node (lf 12147990677) (lf 9298167914032467279916) (lf 12147990677) (lf 12147990677)) (node (lf 1548467) (lf 1130517868833275972) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 936849882931986470) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 123158188507292) (lf 12214452278) (lf 123158188507292) (lf 123158188507292)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (lf 138554371571884) (lf 12080144436))) (node (node (node (lf 4630814725) (lf 14362001424) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 139654620758136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 8781478919489890746382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523849825)) (node (node (lf 7527046286980775231620) (lf 105563719991326) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796967) (lf 1130504671606538262) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 9076734915458884042774) (lf 8120967255) (lf 8120967255)) (lf 3506479)) (node (node (lf 12282224791) (lf 8265060175009817395246) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 1130534362313244752) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 7674674293757002055728) (lf 17114587351) (lf 17114587351)) (lf 3252619)) (node (node (lf 56628540203047) (lf 12885540928) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848834) (lf 8707745983091911983112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 139104933028021) (lf 639043))) (node (node (node (lf 4764803079) (lf 8264925057125391384604) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 1130504670667014152) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 738671705299648532) (lf 44535388905489) (lf 44535388905489)) (lf 3350935)) (node (node (lf 95668115988614) (lf 9298167906335885885470) (lf 95668115988614) (lf 95668115988614)) (node (lf 1107989974287310998) (lf 1130531060825522212) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 104576584825608356753915930) (lf 9002803831672416895012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 253979) (lf 8264961099116549947444) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 6493893499862860808200) (lf 1564735) (lf 1564735)) (node (lf 1908901) (lf 8707746009480191049784) (lf 1908901) (lf 1908901)) (lf 85766403489808)) (node (node (lf 7046897701) (lf 112163608428616) (lf 7046897701) (lf 7046897701)) (node (lf 7047028805) (lf 9076861008551869251592) (lf 7047028805) (lf 7047028805)) (lf 136905775308983) (lf 1116978477548142608))) (node (node (node (lf 1140924421) (lf 9150503880653881835548) (lf 1140924421) (lf 1140924421)) (node (lf 7717969971) (lf 137998104838156) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 7674674278363839266836) (lf 7852433477) (lf 7852433477)) (lf 3195157)) (node (node (lf 1543675923) (lf 8265006130714777223212) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 1130504673351368752) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 8707800041680603316260) (lf 1810525) (lf 1810525)) (lf 3408207)) (node (node (lf 1302559) (lf 9371954894725486215220) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 6789140484234552836104) (lf 12819292319) (lf 12819292319)) (node (lf 8121032777) (lf 8560226106682844512324) (lf 8121032777) (lf 8121032777)) (lf 1134992876326379548)) (node (node (lf 26941055082509) (lf 9298113888429124780108) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 8560081960708442816524) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121032761) (lf 11677319184)))) (node (node (node (node (lf 1138823) (lf 13422362640) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 828740400520151054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1139548161054703804)) (node (node (lf 42334217707533) (lf 7895990176750040891422) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 137998641709076) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 6789194535126662774806) (lf 135804116164759) (lf 135804116164759)) (lf 3326245)) (node (node (lf 14295670933) (lf 139649520484396) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 1130533261996294212) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 891820483057057830) (lf 1826911) (lf 1826911)) (lf 3211625)) (node (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (node (lf 11953832472922519257092) (lf 8707655911099364409352) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2081007) (lf 12214362166))) (node (node (node (lf 13221568645) (lf 17046683664) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221903) (lf 698136016694919176) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806795) (lf 9076680867865308987406) (lf 61028331806795) (lf 61028331806795)) (lf 8523620417)) (node (node (lf 25839664226315) (lf 112160789856286) (lf 25839664226315) (lf 25839664226315)) (node (lf 93694038668630720082395158) (lf 1062934734277804054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120868937) (lf 882795691481808932) (lf 8120868937) (lf 8120868937)) (lf 3359031)) (node (node (lf 14429905047) (lf 11677581358) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 1130534363923857512) (lf 8389107757) (lf 8389107757)) (node (lf 794705) (lf 7305793455477668479024) (lf 794705) (lf 794705)) (lf 3449251)) (node (node (lf 2617548809) (lf 9150539929242110165056) (lf 2617548809) (lf 2617548809)) (node (lf 13423403142) (lf 7674737322161552801800) (lf 13423403142) (lf 13423403142)) (lf 16980549845) (lf 14227767363))) (node (node (node (lf 2617434119) (lf 9150395794262824747036) (lf 2617434119) (lf 2617434119)) (node (lf 3288702993) (lf 1130512367248523272) (lf 3288702993) (lf 3288702993)) (node (lf 123159329734856) (lf 8560027921910960783380) (lf 123159329734856) (lf 123159329734856)) (lf 3383707)) (node (node (lf 26939175854089) (lf 139648580960286) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 101165472088102) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 7674674287159932289060) (lf 2056413) (lf 2056413)) (lf 3260741)) (node (node (lf 1302683) (lf 109963242962996) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 8559928836122088685576) (lf 8523358271) (lf 8523358271)) (node (lf 2007237) (lf 9002902921859335503928) (lf 2007237) (lf 2007237)) (lf 105557613084688)) (node (node (lf 7046832137) (lf 9298113886230101524552) (lf 7046832137) (lf 7046832137)) (node (lf 7047028745) (lf 666609713215078412) (lf 7047028745) (lf 7047028745)) (lf 1144050661371592886) (lf 1144001175226662928))) (node (node (node (lf 13490004103) (lf 116558702215196) (lf 13490004103) (lf 13490004103)) (node (lf 100067639189650) (lf 891797947766325260) (lf 100067639189650) (lf 100067639189650)) (node (lf 134704470319253) (lf 8560172037099036901396) (lf 134704470319253) (lf 134704470319253)) (lf 3293463)) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1044931880975925296) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 8707908128071660404772) (lf 6510321693) (lf 6510321693)) (lf 3424599)) (node (node (lf 10551960982613777399822) (lf 9298276004821570879540) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 8707601867903835865096) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 1134993975838007326)) (node (node (lf 90671650296583557193433100) (lf 138552156323916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 8707691942095406694412) (lf 1663051) (lf 1663051)) (lf 136905641238713) (lf 954862082686615568)))) (node (node (node (node (lf 1089541) (lf 1117004865827602448) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 138552827412566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 1098956382188912654) (lf 130306155323595) (lf 130306155323595)) (lf 2089087)) (node (node (lf 112711552835723) (lf 9371729702649489375262) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 1130517865612050452) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 8560081966206000955414) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326251)) (node (node (lf 47832447049751) (lf 8264961095818015064110) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 1044943975603830854) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1044943972181000230) (lf 6510338079) (lf 6510338079)) (lf 3244397)) (node (node (lf 29140078338053) (lf 136351656640566) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963909) (lf 7305739390291907379208) (lf 13758963909) (lf 13758963909)) (lf 2007157) (lf 12885450816))) (node (node (node (lf 11074183301) (lf 8264852999531353325596) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082866318) (lf 85221278269448) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364644900102929465358) (lf 8560226076996030562318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8120967233)) (node (node (lf 43433863553039) (lf 1008893184392675358) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669491) (lf 137999715450916) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248285167688) (lf 1062939679260983332) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3473723)) (node (node (lf 1515671) (lf 9371900848231422787630) (lf 1515671) (lf 1515671)) (node (lf 16980123837) (lf 1130537662861443182) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 7674737344151785357360) (lf 876647) (lf 876647)) (lf 3391869)) (node (node (lf 7046832167) (lf 123158187999296) (lf 7046832167) (lf 7046832167)) (node (lf 4899528773) (lf 9076689871766028861448) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 15033172035))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 1130531058946473992) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 936830091722539028) (lf 123159329734856) (lf 123159329734856)) (lf 3358987)) (node (node (lf 44531361882121) (lf 7527082324569524437036) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543157) (lf 138002668584998) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 7674728330355460833316) (lf 2056415) (lf 2056415)) (lf 3211591)) (node (node (lf 10478020865789331144716) (lf 1008905279020580916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 9002677715489687502856) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 8781695115361749106744) (lf 7449944167) (lf 7449944167)) (lf 123151745310736)) (node (node (lf 3154468875) (lf 138551887888456) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 7674584201973245181964) (lf 128107132035271) (lf 128107132035271)) (lf 8121147509) (lf 918828887084204048))) (node (node (node (lf 2885804043) (lf 9298167905236374257692) (lf 2885804043) (lf 2885804043)) (node (lf 31339638464533) (lf 1130531059214909452) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 8707908119275567382548) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440925)) (node (node (lf 29139004465171) (lf 112161729380396) (lf 29139004465171) (lf 29139004465171)) (node (lf 499755) (lf 1130512370469748792) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 828759092217905190) (lf 8389369933) (lf 8389369933)) (lf 3293529)) (node (node (lf 8191210140077751713934) (lf 9150449851752004452406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 882780298319020040) (lf 12953575601) (lf 12953575601)) (node (lf 68726792233005) (lf 9003074071839315427408) (lf 68726792233005) (lf 68726792233005)) (lf 1135001672419401772)) (node (node (lf 90673421238059478307602444) (lf 14227767374) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 8560172032700990390284) (lf 1679437) (lf 1679437)) (lf 136905708339384) (lf 864791188308672528)))) (node (node (node (node (lf 1409392645) (lf 136347495546896) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 8781442890692871716878) (lf 114912724033677) (lf 114912724033677)) (lf 1148555360443678910)) (node (node (lf 774704907278172292) (lf 8264961087021922041886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 1130533258775068692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 7305793441184017317910) (lf 6510272597) (lf 6510272597)) (lf 3457325)) (node (node (lf 10671546515) (lf 105564793733166) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 1130537660177088582) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1099008059235991590) (lf 8523603999) (lf 8523603999)) (lf 3195253)) (node (node (lf 98967590576260) (lf 109964048269376) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747289221) (lf 9002839845076273135624) (lf 117111747289221) (lf 117111747289221)) (lf 13724936103172250681428) (lf 112155421147203))) (node (node (node (lf 1105927) (lf 7527046286976412385308) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 792708309462679560) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 675621310516346900) (lf 44535523155985) (lf 44535523155985)) (lf 3219847)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (node (lf 855785096552530070) (lf 882795697320525860) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 761931) (lf 7305703376888051138596) (lf 761931) (lf 761931)) (lf 3408193)) (node (node (lf 12416360585) (lf 136351119769646) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 7674476113383164837896) (lf 12684992669) (lf 12684992669)) (node (lf 13060808272824844697634) (lf 9003056039848619868208) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3359103)) (node (node (lf 3825606693) (lf 139650862661696) (lf 3825606693) (lf 3825606693)) (node (lf 7047028807) (lf 8781695088973470040072) (lf 7047028807) (lf 7047028807)) (lf 113039213253971786519593046) (lf 1144052852273938499))) (node (node (node (lf 13355901063) (lf 918820091125661724) (lf 13355901063) (lf 13355901063)) (node (lf 12886352044) (lf 1130537656016338952) (lf 12886352044) (lf 12886352044)) (node (lf 14430134419) (lf 7305703368091958116372) (lf 14430134419) (lf 14430134419)) (lf 3457297)) (node (node (lf 10035389073414974177288) (lf 8264961094718503436332) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288719541) (lf 138004547862566) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 7674737337554715590692) (lf 1728667) (lf 1728667)) (lf 3391821)) (node (node (lf 85837127663780156267462668) (lf 8265105214304626065460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 8559964864919107715080) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 7674737355146901635140) (lf 7986798663) (lf 7986798663)) (lf 864776894858919964)) (node (node (lf 11745452171) (lf 1117004865827618892) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 936825693676027916) (lf 114912455598217) (lf 114912455598217)) (lf 8121131065) (lf 1135001672419213328))) (node (node (node (lf 11476787339) (lf 139648446742556) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 792718756098211854) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151175) (lf 6789140491931134230550) (lf 5839151175) (lf 5839151175)) (lf 3359007)) (node (node (lf 10182981059645083369476) (lf 116559775957036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007679) (lf 1062950677531951160) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 1044931877552914470) (lf 15101305037) (lf 15101305037)) (lf 3440987)) (node (node (lf 15101075615) (lf 8265060179407863906358) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 1062924286098194440) (lf 565315) (lf 565315)) (lf 16980484301) (lf 1135002771931029550)) (node (node (lf 103915728511141) (lf 16643981390) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 6789068429939049660430) (lf 59928551710733) (lf 59928551710733)) (lf 1007731) (lf 12214255632))))) (node (node (node (node (node (lf 1106053) (lf 918844280247222288) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 9298122900026426048596) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 7674584203072756809742) (lf 59928551661581) (lf 59928551661581)) (lf 8389566573)) (node (node (lf 15944059559941) (lf 9297933719155262193694) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716973740197) (lf 1130531059349127182) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667543) (lf 828744798566662166) (lf 7986667543) (lf 7986667543)) (lf 3522847)) (node (node (lf 14295474325) (lf 9371954890327439704108) (lf 14295474325) (lf 14295474325)) (node (lf 1548459) (lf 1044942876092203076) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1044936275599491110) (lf 16980353229) (lf 16980353229)) (lf 3195235)) (node (node (lf 303139) (lf 8265096208204882935862) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7305703361494888349704) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 864791188510081078))) (node (node (node (lf 9463472261) (lf 15033171984) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 139654889193596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 9002839848374808018958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523849793)) (node (node (lf 918828892453707908) (lf 9371810767442782191646) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 1130511268676403222) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885321) (lf 9003056025554968707094) (lf 8120885321) (lf 8120885321)) (lf 3375413)) (node (node (lf 14429708439) (lf 112161863598126) (lf 14429708439) (lf 14429708439)) (node (lf 4094074909) (lf 1130537660848177232) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 8560118009296671146032) (lf 14967038111) (lf 14967038111)) (lf 3277175)) (node (node (lf 88859811120685952352403462) (lf 7896161332227578953792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8781532959386884407304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712114389) (lf 136347495546947))) (node (node (node (lf 1543626759) (lf 95667980976156) (lf 1543626759) (lf 1543626759)) (node (lf 3288719377) (lf 882790748243132424) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 6493992585651732906004) (lf 53331750395921) (lf 53331750395921)) (lf 3449251)) (node (node (lf 9346855575561) (lf 9371954882630858309662) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 1062939682415673380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 9076590807967389319204) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 221203) (lf 100067638165556) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 6789041405042750504968) (lf 4362592311) (lf 4362592311)) (node (lf 2007277) (lf 9002893914660080746552) (lf 2007277) (lf 2007277)) (lf 94562496643088)) (node (node (lf 7046733833) (lf 13422411848) (lf 7046733833) (lf 7046733833)) (node (lf 4899512329) (lf 6051171644292049518604) (lf 4899512329) (lf 4899512329)) (lf 140204310192311) (lf 918821190502694928))) (node (node (node (lf 40133315338245) (lf 1008892084881047580) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282405043) (lf 792718755963994124) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 8560117993903508357140) (lf 5704818709) (lf 5704818709)) (lf 3277077)) (node (node (lf 82814444134824463330082835) (lf 105564659515436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 882802294390292528) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 8781587017975575740452) (lf 6510321749) (lf 6510321749)) (lf 3457359)) (node (node (lf 10551816850382935736334) (lf 136351522422836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 7305649318299359805448) (lf 17114325175) (lf 17114325175)) (node (lf 1621361843598311496) (lf 8707800059272789360708) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 1144000075715338268)) (node (node (lf 59926672416805) (lf 117661435084876) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 7231952416195958210572) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775554793) (lf 1116988373152940048)))) (node (node (node (node (lf 1204359) (lf 112155421147152) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 139652204838996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 882783596853903374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1139548161054572732)) (node (node (lf 42334217805837) (lf 8264925058224903012382) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 792718756500865044) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 7231916392896497319958) (lf 135804653068487) (lf 135804653068487)) (lf 3211559)) (node (node (lf 117110136348821) (lf 8264952088618760306734) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 1130534361507938372) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 1044942872669356070) (lf 6510338135) (lf 6510338135)) (lf 3260777)) (node (node (lf 1351717) (lf 9150593966940080570422) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 9002803816279254106120) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1958062) (lf 918839882200670272))) (node (node (node (lf 10000375941) (lf 6641539521041959993372) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1130484879457419272) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523106831) (lf 8560181040999756775438) (lf 44535523106831) (lf 44535523106831)) (lf 8389599329)) (node (node (lf 25839664226311) (lf 9150503881753393463326) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730989123407855654) (lf 1130534358420930582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449786155080) (lf 891802890870767652) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3424567)) (node (node (lf 1237141) (lf 1144009971320078382) (lf 1237141) (lf 1237141)) (node (lf 8389107741) (lf 1130537662458789992) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 7674728336952530599984) (lf 15101321425) (lf 15101321425)) (lf 3187075)) (node (node (lf 7046750245) (lf 8265105220901695832128) (lf 7046750245) (lf 7046750245)) (node (lf 117661167575174) (lf 8560181037701221892104) (lf 117661167575174) (lf 117661167575174)) (lf 16980549813) (lf 1135023662652096579))) (node (node (node (lf 4764917767) (lf 8264961085922410414108) (lf 4764917767) (lf 4764917767)) (node (lf 35737416605713) (lf 936833943771676680) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027423944) (lf 828743699055034388) (lf 14027423944) (lf 14027423944)) (lf 3211529)) (node (node (lf 44531361898505) (lf 7084333445201925619756) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136309) (lf 138001057775654) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 8560118002699601379364) (lf 1810587) (lf 1810587)) (lf 3293509)) (node (node (lf 1269907) (lf 112162266251316) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 6493920521460625080328) (lf 4228309039) (lf 4228309039)) (node (lf 2007205) (lf 8560226100085774745656) (lf 2007205) (lf 2007205)) (lf 109955994902544)) (node (node (lf 7046897673) (lf 117661166649416) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 6789068428839538032652) (lf 114912455614661) (lf 114912455614661)) (lf 136356019486902) (lf 783720896249823248))) (node (node (node (lf 13490004101) (lf 8265105201110486532124) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 1130512367516958732) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8560181044298291658772) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326231)) (node (node (lf 14161436819) (lf 918828887218683948) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 1130531061630828592) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 9003056033251550101540) (lf 6241820749) (lf 6241820749)) (lf 3178841)) (node (node (lf 86441664369572064459407374) (lf 9372062981116543303732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 9002749773083725561864) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 9076734941847163109446) (lf 7315742763) (lf 7315742763)) (lf 1144001175226966046)) (node (node (lf 90673421238059478307651620) (lf 139651667968076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 9002839847275296391180) (lf 5302231115) (lf 5302231115)) (lf 136905708437736) (lf 1008905279020367888)))) (node (node (node (node (lf 1409359877) (lf 1135019264605519888) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 6789194530728616263694) (lf 114912724082829) (lf 114912724082829)) (lf 8523800687)) (node (node (lf 95118293049477) (lf 8264952079822667284510) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1044920335634071572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 9076590800270807924758) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375405)) (node (node (lf 10256777031044682629126) (lf 100067235512366) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1400987) (lf 1130531063107223622) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 1044949469739221030) (lf 6376054863) (lf 6376054863)) (lf 3342701)) (node (node (lf 10773132750418740527108) (lf 138550679928886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 7674674271766769500168) (lf 112713432342661) (lf 112713432342661)) (lf 68727597867061) (lf 1135012667535679552))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 137997836402696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929432590) (lf 8781587005880947834894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1729451534196670528)) (node (node (lf 43432789794827) (lf 10603839518) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505339063) (lf 792723704772952100) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956272712) (lf 1098968476816818212) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3506491)) (node (node (lf 12416376969) (lf 117659421818926) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 5239505895649074839560) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 8560181059691454447664) (lf 843843) (lf 843843)) (lf 3416479)) (node (node (lf 3825524745) (lf 9298167925027583557696) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 8560226073697495678984) (lf 57729259987013) (lf 57729259987013)) (lf 69827109511223) (lf 16643981379))) (node (node (node (lf 13355786375) (lf 9150449837458353291292) (lf 13355786375) (lf 13355786375)) (node (lf 11879694508) (lf 1062934733338279944) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 1044916484390043668) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 44533509398541) (lf 8264952087519248678956) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023605) (lf 127553751547942) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 8560172045895129923620) (lf 1826971) (lf 1826971)) (lf 3260743)) (node (node (lf 10478164980977407000588) (lf 12080234548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 675614713446580232) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 9003056044246666379320) (lf 7047274567) (lf 7047274567)) (lf 548880)) (node (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 9002749775282748817420) (lf 114912455614601) (lf 114912455614601)) (lf 991351) (lf 1008900880973791248))) (node (node (node (lf 80396297311661228071944203) (lf 9371954881531346681884) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 64325255864357) (lf 1062934733606715404) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 9003056024455457079316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693)) (node (node (lf 29139004465157) (lf 9150503889449974857772) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007677) (lf 1130517868027969592) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 882802288551657510) (lf 6241755165) (lf 6241755165)) (lf 3342681)) (node (node (lf 1302685) (lf 9298023804341949300790) (lf 1302685) (lf 1302685)) (node (lf 12953559217) (lf 891787497707978760) (lf 12953559217) (lf 12953559217)) (node (lf 1639378441399517260) (lf 9076861061328427384936) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 1144008871808360492)) (node (node (lf 97318390292645) (lf 1008923970718318670) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 8560181039900245147660) (lf 44535388921925) (lf 44535388921925)) (lf 136905574121656) (lf 100060793061392)))) (node (node (node (node (lf 4630618117) (lf 139646433083408) (lf 4630618117) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 9298276029010826690656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 7231952417295469838350) (lf 121510062301325) (lf 121510062301325)) (lf 1148555360443547838)) (node (node (lf 918820095354028164) (lf 100066161770526) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 1130537656821645332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 8560172038198548529174) (lf 5839167561) (lf 5839167561)) (lf 3506477)) (node (node (lf 12282159251) (lf 9298023799943902789678) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 1044949473161969744) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1108015258624950310) (lf 15101321431) (lf 15101321431)) (lf 3277173)) (node (node (lf 3691372583) (lf 8265060184905422045248) (lf 3691372583) (lf 3691372583)) (node (lf 954875284611965060) (lf 7305793433487435923464) (lf 954875284611965060) (lf 954875284611965060)) (lf 13724936103172250435636) (lf 13690830915))) (node (node (node (lf 1006706695) (lf 8264916049926136627228) (lf 1006706695) (lf 1006706695)) (node (lf 3288719405) (lf 1130500272620437512) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412361) (lf 6493929535256949604372) (lf 53331750412361) (lf 53331750412361)) (lf 3260675)) (node (node (lf 783713206178758790) (lf 9371900839435329765406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974287311026) (lf 936838892849070116) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1007711) (lf 7674638258362913259556) (lf 1007711) (lf 1007711)) (lf 3440961)) (node (node (lf 1515657) (lf 138550143057966) (lf 1515657) (lf 1515657)) (node (lf 16980091053) (lf 8559919828922833928200) (lf 16980091053) (lf 16980091053)) (node (lf 1941737) (lf 9076843016143592292400) (lf 1941737) (lf 1941737)) (lf 3383707)) (node (node (lf 3288637449) (lf 9298276011418640646208) (lf 3288637449) (lf 3288637449)) (node (lf 4899528713) (lf 9003056017858387312648) (lf 4899528713) (lf 4899528713)) (lf 113038991888536552793096246) (lf 900805692213133328))) (node (node (node (lf 891795199122014343) (lf 7822338307344378200092) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1466419) (lf 698139315498287116) (lf 1466419) (lf 1466419)) (node (lf 117661972979858) (lf 7674638249566820237332) (lf 117661972979858) (lf 117661972979858)) (lf 3490065)) (node (node (lf 10035389090457605750796) (lf 100067101294636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416639157) (lf 138004682096678) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 8560181053094384680996) (lf 2056395) (lf 2056395)) (lf 3457357)) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 8707538817509052563464) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 8560181070686570725444) (lf 7986798631) (lf 7986798631)) (lf 918820090991370268)) (node (node (lf 95669055742090) (lf 1144026463994495052) (lf 95669055742090) (lf 95669055742090)) (node (lf 128106595131529) (lf 1098955282677284876) (lf 128106595131529) (lf 128106595131529)) (lf 991337) (lf 819750793317302288))) (node (node (node (lf 13624270987) (lf 9372080982320913285148) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 792711607997562894) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667603) (lf 7305649325995941199894) (lf 7986667603) (lf 7986667603)) (lf 3408159)) (node (node (lf 12147925139) (lf 9150539918246993887276) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 1130537659237564472) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1098975073886666790) (lf 16980386013) (lf 16980386013)) (lf 3473755)) (node (node (lf 1581213) (lf 112162400469046) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 1098953083654029320) (lf 581699) (lf 581699)) (lf 16980484269) (lf 1144009971319988270)) (node (node (lf 97318390243469) (lf 16912449614) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8781325797102559870990) (lf 59928820162629) (lf 59928820162629)) (lf 1007723) (lf 1116992771199516688))))) (node (node (node (node (node (lf 1138821) (lf 963880277192015888) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 8560027918612425900046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 114852565098911132447113276)) (node (node (lf 24740957921293) (lf 9371720695450234617886) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 1062934733740933134) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 882787994900414486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195173)) (node (node (lf 12147925125) (lf 136350985551916) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 1130531062973005892) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 1062950674377408550) (lf 14832738461) (lf 14832738461)) (lf 3309923)) (node (node (lf 319523) (lf 116560447045686) (lf 319523) (lf 319523)) (node (lf 11953868503918762827842) (lf 7674638242969750470664) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 61030076637231) (lf 100060793167926))) (node (node (node (lf 10000343173) (lf 16643981328) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 698134917183275016) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 7305793436785970806798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523817057)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 936831194120192022) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510256201) (lf 792723697592221732) (lf 6510256201) (lf 6510256201)) (lf 3391797)) (node (node (lf 12282159239) (lf 963865983540903982) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 1062977065811017832) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 8707691961886615994416) (lf 17114587295) (lf 17114587295)) (lf 3309943)) (node (node (lf 3288653861) (lf 8265096213702441074752) (lf 3288653861) (lf 3288653861)) (node (lf 118210990497927) (lf 9002893888271801679880) (lf 118210990497927) (lf 118210990497927)) (lf 16712114357) (lf 138546787237955))) (node (node (node (lf 2617368583) (lf 8264952078723155656732) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 1130511267736879112) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 6789140490831622602772) (lf 53331750363153) (lf 53331750363153)) (lf 3482023)) (node (node (lf 26939175854093) (lf 136350046027806) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 96767425511462) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 7231952429390097743908) (lf 1810643) (lf 1810643)) (lf 3195205)) (node (node (lf 221195) (lf 8265006135112823734324) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 7231763262812585050120) (lf 4362592303) (lf 4362592303)) (node (lf 1941701) (lf 8560181064089500958776) (lf 1941701) (lf 1941701)) (lf 95662008287248)) (node (node (lf 3825606665) (lf 116561655005256) (lf 3825606665) (lf 3825606665)) (node (lf 7047094345) (lf 6493893502061884063756) (lf 7047094345) (lf 7047094345)) (lf 139654621749462) (lf 10603446288))) (node (node (node (lf 4899086345) (lf 10469621788) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 828747552983023628) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 8707691946493453205524) (lf 7852433429) (lf 7852433429)) (lf 3162391)) (node (node (lf 12013707411) (lf 7527172396562072010796) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 891809493645049904) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 9002947946860493013028) (lf 6510321741) (lf 6510321741)) (lf 3539279)) (node (node (lf 10551960965571011592206) (lf 138550545711156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 7674584199774221926408) (lf 12819226783) (lf 12819226783)) (node (lf 16712016073) (lf 8707908145663846449220) (lf 16712016073) (lf 16712016073)) (lf 819741998096760862)) (node (node (lf 59926672416781) (lf 123158993305676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 7674674273965792755724) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905775554745) (lf 1144009971319816208)))) (node (node (node (node (lf 1204363) (lf 1008918473160097808) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 123159664394326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 936826793187655694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1139548160517701820)) (node (node (lf 81000834017446539126980612) (lf 95668115193886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859493557) (lf 891797948303196180) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 7305703369191469744150) (lf 135804116066455) (lf 135804116066455)) (lf 3260711)) (node (node (lf 7822230220957683957892) (lf 98967723868206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1098986071620747332) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 1062957271447273510) (lf 6510338127) (lf 6510338127)) (lf 3309929)) (node (node (lf 3557138469) (lf 9298167919530025418806) (lf 3557138469) (lf 3557138469)) (node (lf 11953868503918561476612) (lf 9076590792574226530312) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 17047609518) (lf 105558351306816))) (node (node (node (lf 11074117765) (lf 7526983236581629083676) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969082510) (lf 738675560167014408) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 100949364644900102929465414) (lf 8781541969884674048014) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389599297)) (node (node (lf 25840603766799) (lf 9371864810638310735902) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 1130537656955863062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634376) (lf 936838887815561252) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3359035)) (node (node (lf 10134659209) (lf 116559910174766) (lf 10134659209) (lf 10134659209)) (node (lf 12953559221) (lf 1130534364192292972) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 8560172052492199690288) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 3825606695) (lf 117660629778496) (lf 3825606695) (lf 3825606695)) (node (lf 14362927238) (lf 8707754990291166740488) (lf 14362927238) (lf 14362927238)) (lf 139104664330421) (lf 14362001475))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (node (lf 4362477585) (lf 1130517864806744072) (lf 4362477585) (lf 4362477585)) (node (lf 15034097868) (lf 882786895388786708) (lf 15034097868) (lf 15034097868)) (lf 3260681)) (node (node (lf 44533509398543) (lf 8264925065921484406828) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543159) (lf 138001863180326) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 8707691955289546227748) (lf 1827027) (lf 1827027)) (lf 3342661)) (node (node (lf 1269899) (lf 9150503893848021368884) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 7305577260705321746440) (lf 4228309023) (lf 4228309023)) (node (lf 1613989) (lf 8707800052675719594040) (lf 1613989) (lf 1613989)) (lf 112155286855696)) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 6493992581253686394892) (lf 128106595147973) (lf 128106595147973)) (lf 139654554370230) (lf 864785690750451728))) (node (node (node (lf 109960357789828) (lf 117658213859356) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579221) (lf 936833944040112140) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 8560226080294565445652) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 7822338316140471222316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 1062946279485440048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369941) (lf 9003074047650059616292) (lf 8389369941) (lf 8389369941)) (lf 3211609)) (node (node (lf 10671546511) (lf 8265006136212335362102) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 792708304429432840) (lf 4362543153) (lf 4362543153)) (node (lf 1941613) (lf 8707908146763358076998) (lf 1941613) (lf 1941613)) (lf 94563235029036)) (node (node (lf 90673421184014633310388236) (lf 9298276018015710412876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 7305793435686459179020) (lf 13758980235) (lf 13758980235)) (lf 1121531563521933496) (lf 12080021520)))) (node (node (node (node (lf 2483101701) (lf 117653516173328) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 136354475212896) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 7674638246268285353998) (lf 112713566560397) (lf 112713566560397)) (lf 115457101795695841518534718)) (node (node (lf 112711552835717) (lf 98966650126366) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 1130531059751780372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 7231952421693516349462) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789)) (node (node (lf 10256777044238822162438) (lf 864786791201767470) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 1062958374113345606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1062977062656868390) (lf 6376054815) (lf 6376054815)) (lf 3285391)) (node (node (lf 99517413499013) (lf 139650191573046) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295834821) (lf 8560117987306438590472) (lf 14295834821) (lf 14295834821)) (lf 66528305913909) (lf 1144019866924638272))) (node (node (node (lf 13221798021) (lf 9297870667660967264284) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731410574) (lf 792708304429342728) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 9076842997451894620174) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 43433863667727) (lf 1134993975838097438) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 1130500274499485732) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956256328) (lf 6789194542823244169252) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 3350935)) (node (node (lf 1220745) (lf 123156980039726) (lf 1220745) (lf 1220745)) (node (lf 12685058205) (lf 6493884492663606050824) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 9076689893756261417008) (lf 843811) (lf 843811)) (lf 3441021)) (node (node (lf 7046897703) (lf 136352327729216) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 8707800026287440527368) (lf 40136939708425) (lf 40136939708425)) (lf 66528440148023) (lf 16912449603))) (node (node (node (lf 10134610055) (lf 7822320292945868685340) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961004) (lf 1130533257969762312) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1062930883167961108) (lf 14430150867) (lf 14430150867)) (lf 3375377)) (node (node (lf 44533509398537) (lf 98967589650476) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 138004279394342) (lf 8120639541) (lf 8120639541)) (node (lf 1728715) (lf 8707745998485074772004) (lf 1728715) (lf 1728715)) (lf 3293511)) (node (node (lf 10478164998020038606868) (lf 1116991671688085556) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 6493929528659879837704) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 9003074058645175894072) (lf 7047274535) (lf 7047274535)) (lf 138546787147792)) (node (node (lf 11745468587) (lf 9298276015816687157320) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 792710503452688396) (lf 128106595147913) (lf 128106595147913)) (lf 991349) (lf 11543085072))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 698139315632504846) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 738672804811276310) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 46732801187861) (lf 11543363628) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 1044936279022436408) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 891809487940616230) (lf 8389369885) (lf 8389369885)) (lf 3359067)) (node (node (lf 1581215) (lf 8265042165009354391606) (lf 1581215) (lf 1581215)) (node (lf 12953526449) (lf 936823494652772360) (lf 12953526449) (lf 12953526449)) (lf 1639378441399517228) (lf 95662746656814)) (node (node (lf 97318390292621) (lf 14362001486) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162635) (lf 8560226075896518934540) (lf 59928820162635) (lf 59928820162635)) (lf 1024123) (lf 954863182198259728)))) (node (node (node (node (lf 2483200005) (lf 1008922871206674448) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 9372081019704308629600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 7674674275065304383502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1148555359906676926)) (node (node (lf 918828891447050372) (lf 864777995108745246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 137998775926806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120885333) (lf 7674737329858134196246) (lf 8120885333) (lf 8120885333)) (lf 3359023)) (node (node (lf 14429642899) (lf 9371810776238875213870) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 1130531063778312272) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 7231952435987167510576) (lf 17114603743) (lf 17114603743)) (lf 3162487)) (node (node (lf 3154436103) (lf 112163071557696) (lf 3154436103) (lf 3154436103)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (lf 16980582645) (lf 1135019264605519939))) (node (node (node (lf 1543577607) (lf 94568469331996) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 828747552714588168) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523123217) (lf 7231799298206673846292) (lf 44535523123217) (lf 44535523123217)) (lf 3293443)) (node (node (lf 86871016292486) (lf 117658348077086) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 1130517866685792292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 8560081973902582349860) (lf 680011) (lf 680011)) (lf 3473729)) (node (node (lf 101165137297544) (lf 139649654702126) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 6051171642093026263048) (lf 16980091037) (lf 16980091037)) (node (lf 2007273) (lf 7305793459875714990136) (lf 2007273) (lf 2007273)) (lf 3506559)) (node (node (lf 7046832165) (lf 9372081002112122585152) (lf 7046832165) (lf 7046832165)) (node (lf 5436416069) (lf 9076842994153359736840) (lf 5436416069) (lf 5436416069)) (lf 140204444672215) (lf 1008892084880637968))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 738675560435449868) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9002803822876323872788) (lf 1744981) (lf 1744981)) (lf 3522833)) (node (node (lf 10035389090457605750792) (lf 7822284272944942678060) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 136901614297269) (lf 138005084799014) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663131) (lf 9076689887159191650340) (lf 1663131) (lf 1663131)) (lf 3539277)) (node (node (lf 121506572181645) (lf 123157382692916) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 738665108229881864) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 8707755023276515573828) (lf 6912794663) (lf 6912794663)) (lf 85767142006812)) (node (node (lf 1417261) (lf 8265096220299510841420) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 6789194529629104635916) (lf 128107132035209) (lf 128107132035209)) (lf 8121032761) (lf 864786790262095888))) (node (node (node (lf 7453250302387237781643) (lf 7527046288075924013086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 828747553117241358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054807) (lf 7674584207470803320854) (lf 6376054807) (lf 6376054807)) (lf 3440927)) (node (node (lf 14295408787) (lf 117659287601196) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 1130512371275055172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 882806686598234150) (lf 14832804045) (lf 14832804045)) (lf 3539291)) (node (node (lf 1843357) (lf 954863182198456374) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 1107960283042988040) (lf 614467) (lf 614467)) (lf 15906480301) (lf 1008905279020367907)) (node (node (lf 130304007577765) (lf 17046683726) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 738668406764765198) (lf 44535388872717) (lf 44535388872717)) (lf 2072827) (lf 105558351282192))))))
set_option maxRecDepth 524288 in
private def p23474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb22b8c5710b351936150800107621934159c05507550a8666d800119c20ecc714411980020ec42b48ce0807f1cbc38840198e7a1abc17f400199c2006401d866900b6015402c8caf18fe2d9c60281870d8e00fc2e885e90bd633a467382a90aba12142c885bd0e4a1ca438b86b70d1e193c33681a5022e046400080af00d100fe3638059180a01545b3805b18fe32bc01d81b1197a150466986d7074e00fc67482a9090a0dec1508e20807f2afc55e803f0b9a031415982b517a607dc393c37704b51b5e55f853f0a7a339c67185d70c0a118c4eb89c90a021822363ccaf00aa2d9c0da8cca8cd30064334813d0d8d03ee0718465004203ea363cce10d8e0062366c227062d1b1e66d8caf0abe2d9c3348e310ba217a42f58ce919ce38ac24085910dae1c0439385bd05521b32334ccdb0c9a32bc2af8ccb00a631fc152837d007619a2326c64d16cd00fe2a0853f19a600fc673401999c200645b38e1900322d9c670813d0262332c66d86c718fe38b4241804d07ba334c6d98e129c5b0a9465746c78d8e332c0378027189200ac669804d090632bc1528db38bc236ca70cc3d7075511de2e182c088e711cc26384769b67038c232811709661bd633686b70de919a624183a50daa1c5c334811701c6384a672c02500dd1b1e0988c7e8ccf0c1411742a180421194071838d022e1b14031c72d0ccd0066670801905421744031864d0bd6339c2f48ce9195e1b342ae8485055216442de87210e5e1b1c24c8e288d9b04cc63f46658d8e119439786ef096d0a8603080630cca2f4c06880c5197a301465781b519960ddc2a08cd31b660a840c38e190d9a1c043488259042a08ac0d2855919c91a3624183a48ccb018c0308caf036a06c46658cbd0cca32bc674855d0a82334c1bd818706ee36cc1508259042a0694346872f0d8e0e342328e209b670dec177826d027204cc6248c7f01c611946d946658a82334c65781b1197a06d46658063157e2af470c86cb0e2e19941bb825b0a7e339c2318e3305de09b409c8133189238b463f4e3385660ad40fb4e318ad215041f14e2f81c6045a716c0e301f5122624484e09c57010c2ad40198032338201fc03f1c55388e1bb82588e0b1cbc382853a8e3f1cb438f464d9c46332a00cc54119a6006465780410a7e19346734e2b8032193624c864d00d138a62a08cd29c4f000408b4e25801e028a711c1b5195d388609c8c489c3f197433e464d8c9a1b1a70ec15d021d386e00c84989c33006424c853f19cd156e1be855b09020e92100c5dd0ac907de10081f7062d385e268841e89330dec231838c892f125c26784989c2b115c24a4e13826e3122708c4650719383e1be83a5022a383436a42c380aa0eb2160c2c106160b0a706c7170cd10a7e02c83aa853b0a7c181829c9c17132c26283650c39375e2e08dd69c1300bc0cd4e07889213ec214469b8e321a6a702c1d10445380e03b809a9ae30d8415d465f9c06197c7018d4c8cbf176c6b8440b8cbe102c36186de90bf022c42f4e038bc617646a84e0180ee02f204fc077013d37fe1358316881f0d6c20746ad8e561ab26fec077013937ee0a7814901391c6e397871a9bf301dc05f41d983b2004238ec7170e391f861328316843308643f0464d8e5e19326e9c00d1ba537de0eb822e8e6f1cdc374c72b0dd137d65078df3904611044fb438b86f60e2a1d1c37d07451b4639686d087830dec1e0838a9be316340eb831683f307e418b461f8b5e1832292c3ed09ce1022092c1250a4a05ca052c52706d6187a050c0a1000e02926f7c44501b937b627f8391084137ae30085230b8a18726f4c14306a602dc0b54de78666379627e8dda881f075c12882348817102c25d840e9bc718041af861e9bc3191433f4ddf942e188450d4ddd9366286c3128a188c1f14143074ddb8bfe18342a2860e8c7700d41ce4639800618ec31c4dd980b6123c1d74dd786ca186a6eac5290305374e00780be9ba314bc22785070305218e3ec8863011621026e7c0370021373622b84e08cc71cbc33146878dde1cbc343468b87a60eaa321c6430d1501fe0a7807e9b6736cc1c64dcb8112022c41f46f18e2e1bc26e4c3af07c9371e2328c549b8b188c4844dc386b60de26e0c4311b7f191c3404dbd8c02187a6ddc0ff021200426dcc4ff08dd36de0be88349b6b13ec22484208e470cc41bc46558d921c8c32a46e18e7a1b826d9c0fb0d9636c638b86648e271c8c3894daf9b4612ba6d6c4fd1b570ce4375c5ff0c1d1b9639786c68c8f191c37246978e6a1a5a325c64b0dc210d2322c6450dd536a628284269b4f0cc46cc4da58966368e363872f0ddd3686354872b0ce5186e300861a9b3f1b1c397870a9b3b052c0a780be9b370c4411c4d9983ae083a6cbc80b049a23aa6cac80b138a02c44534d9387de13826c8c24f1015363e2ff833d0b0218426c6c05100de001c05f40c3868a030a6c5c6470cb60372338c6bb0cbb1cd433846498c9219726c4c33504111a9e39a86a69b0f016c1d54d8584ca360e0eb8335062d36060a084f702ad030e12f82ae8183030400580c28d431c64350469f8e7a1a7a399c7350e6535fe02880be9afb1ae433dc73d0cf51a0e38186828e771cf439d4d7b8c9219da6bcc141010e05646bbc0dd11eb19c439a86588fb335dc47a80890fb135de043808d1025) (q (ReplayFast.packedGroup 6 0x79c6ce8a2b018e1f4a200c1e7060e0c5410784df09aa13342128a4d080214c429588f0876f29bc58080d50fa5078e26f84cd144e00ac0148027084e078c52f81bf14e20edc5378a5d14d21a2e26684db08de119447743b794ba29a426684db07be1a2c535846f0766079623289c6811f39cc7368307062a083c73c8b1d03ca023c0e58d9d1505023e0e5808f160a00dc0de8ac0811f03441db808e83cb07940e58b1283cb034426f84cd07560ec41e6842703ca36740f38e7715010796068808f03c92c7673c8e7b0802072c58e4e7b81a2079c1838315041e137c26684250fa539e602f85431cdd023e202808e95772aec01b802b145d2aee5228029157539de20287d29ceb289c739c1b114c107960e58b0483c7078c0f28a7483c7078c0f38ac494df29bc20083fd14d129be5378405160139be7378e71834e06f45194e6f956206c45174e6d829a053c00841e583ca297a30fc5010672187a735c08d02b1399621c84e7011a05646788e649cd3151c2a2846c8d7b1ab435e4e678a2217e40a084eb0cc13996273840c9cc70ebc1f14e6189d6397a0f9c4d709a212520f7c1f305e607ba72fc329010e056272ec4510845396e6b18bb5076e35aa72cc33f0c1938ce2848e329caf040c14e4e45863a08fc7224ceb96d633ac0dc8cb29cab0da411bc5bf0a461872119c237061a08ca722c1d103e117162e28e449ca704142374e518a3e393e1b48dbc9c9b1b6c3404e4b8b320a02077c45b01dd392619986ea9c8f131c24a4e4582560afa721c6a904fd39062918de29c6b0ca46ac85990cf21ce471a4e3f9c76088a71ec5c10c3938ee34186a29c73067410e4e3785fa09fa71ac57309e6181a719c33f0dd538b63548698881b0fb42064e2b8b461832714c63f0a75388612f82cb0501387627e8e19867a376a709c4d108493846356867e9c1f06ac67d4def8a9208226f5c103053537a622b84929b6706741564da587da10ca6cfcdbf086505b628c8113074237040b64d8f88ae11b26c2c30d041535e612f80189aeb33c42044d59864613b40468d1d81ee056a678c6db0ce933a604580af048205ac6f78ce78cb61a02671c465004236941504ce187ae0b0a073c0e704d5337e350865299b70dac293861c99a7147c30e4015802a0f143274ccb805a387265ec031073903a6074845c995f042c14d416f82de015c6fc4bc387a60a7a214c429178632bc67881ab1a3932be2148bc31a3a06e42a18d74990709941b082be98ff131424a4c7d866a366263dc11f01dd31de24183b90749000e0718003022d312602a8e188d1b038c038801b06fa1a342464c0580aa0f5c03744298852301467885431aea06dc68e4c05835234725e9c02b07ba01ba214c13d1ab1108e21184c908511c662418718891b01342464b67890631ea55fc265052d2af62328c4a8b7b12142de47018e0231f232acd9f0ac9023e038801d03ce023c32a838a8de7120c63b40478abe0df4023818701c6008431c80a90de5275e1fe83c08967119425949c989f614c240bc365062d1cbe37886d48ab7156c240872e8e131b4438485648e7b13f430446918a5600020d2c69103491cd624188168e5f1b5437884b48e5b1a4c33746658cca1ada395c4f908dd1ca627d841e858b0c0416247258c0a167224cc02109311c662408c828e2f133c29847118ff6044c411470784d203ba37bc6f7199a32a40d98cb68e03120c2428cde8dff1a1426146fd8a4e05ca37dc51f0a611be61f7807e8007383400146c58c6e1b1220bc079082e0fc237bc6f7197e06bc65846f7836e072465346f3809a383a361c3291af1187e2ff861e8a4b10e429241578282055a0b2c14302c905ae0a1816a8c0f17dc3034195830a06520acc14102b1056e0a0815a82a705040a94155828205521c3c37b070d0e261bd8388871f0dec1c740c38592030a0b6c14302d905a60a1816882cf050c0b341a5830e06921d2c37d0749185e2fc86168d6f0f0c36346858d861a1233cc6c30cf1075635b81d48c831adc32046518d6e194231fc7010c7d1b7638086f28cd71c0433546db8e321b7232dc7190cb51aa639586a88cc31cd4330463d8e6a18f235ac7350db51a4e39e869281cb1cf407240758e7a01d2355c73d0d5518de39686368a771c1c29d44c38dfe130a359c6fb09851ac637e84c28d271bdc26146618df2130a17fc6b505fd194e35982fe8c7b1ac417f41d58d260752072c66101c901d63298074800718f400146378c6e000a31fc63f000519063208002824b052c092460f8bfe183a381c5191bd103be0a680ee8c33180430c461d8c0218720b0c14902c118362ff860c8c1717fc30546098bfe18220b9c14b02e518462ff86108cd30d946f540a58c020292109c5051b1d046e08d8010841b08341828212800319a400046f589321b5e6d184b6800332bc00081b719951b1e010864e8d5f09646c1825a8d1f0d846c246778cee0bfc38186b48cd304f4334468d8c721b4a336c6f5022d19a65b38001037232ba327c37b1c2119360b181828b3719c41b8448d86fa1a321c6c0e909c10a861bd838c823301641d74001854200041d8859b0c9a338408c85eb19ce17a46748591195e15742e8804b090a0aa42de87290d6e19b47178c49091a04ec5b3448d99c200041e28e2889131234244459b9b0e31fa247c05b091e) (ReplayFast.packedGroup 6 0x79c56a81ab1581079e0dc81c51561079657b81b91595028e51981ad145d01960e681b515a900c629e8030807b00f457b4047808a38ba018c13d00622bdc2a4803d958206a456a4031827a1524009c013038606b45654013957206dc558400381462c8400183b100262c240188ac50046217452a83df07aa2c9c58b855503862bec09a8aab091a1b4c372864f02762a62018c00301462c84018802914aa00f458b83d30fa500f6018800300520e7c009854307c900c60188543164d00c6001814d029e00c452a803380d60042018c5610fa5009e1cf83e48027028c590800307b629541ec87d28007004c0f28003150e016402881e68007079400980031556014c02d81e68007009c58480030062295400b80328063000c02381e5004e2c240518b2100ca00c452a8a75003600f2023c01300aa2c5c0888ad909aa0c3c18984db027a124c57d82bb09060a943fc40038026011c52a8055162e0df456c8187004e2c2401d80a3164200c453a8071027a04dc57d8a9909060a9400141e7962e0ef452a41e5804e2c24009803b01462c840238a5500a201540298a8715b22c5c5558031026e061c2af8a750d1a2a62023c02716121cd40138b09038a00ce2a78ac4804f009c00984d509b600cc52a805100aa014c5438ad9162e2aac249855f0906123440386d3008e00f609b8a9880672b6401980270706133426d8139153211bc0f24033836a2bea013c027078a2952013c01300aa0ecc58b401380262c9c3e88b090786079c53a87d1161239b46ce8a8700e200741bd84cd09be109c18a83070292009c52a80c5076e1ef43a682110066065c54c87e901ee03cc150803d0d89009e73687d11612133426f81e7084e29d418a83070292136c013802908de2a64108846510ae270404688e88fa305340a78011029e05346e78ac500262c9c01581c514a9079e0098b270292053c0f387d1013607f456281c519ca29523e8c025005e29540e28ac4806300c420d8dfa83cf2bbc0098b27062a0c1c0a4814f03962954012809b03ce082a10cc315060e05240a7809d014200bc105401381462c8410c8a55029a053c3e8801315de00440de802f15891f460518b21029a053c22684510fa2004404b818104b51f4626f84cd0a82109a10cc4df099a33945e984270899028e10c80a30e6b150459340a381462b140d68ad888030f441594219886e133426f841f01462b142008a751bf6009439a8a5483c708ac06040a3880229d421b84df029a13340a7802f0fa2028c58b8ad9080229d418a830f03c62a1c216880515de08bc0678218900b00bc0a4814f1009078e2008a75005e05240a781e315de20160fe809a83c701440f18a548147015452a8ad9080229d421b80a303fa06c457740a3805e137c0a484cd029e028c2a7841e8fa3373c20f8dfa8803100452a87d10a861f4a3e8cad9158a10040d58a548e6b06ac56c440188021f445434401829a053c42e8a5515b210042168b1700aa0eac1eb8b27002200a4402440190ba295406484d509b6100402a8053162e2aac24987348803217452a80c9086e137c2668081084a100458483ff1019217656c87d30356150c562483b80b202fa402c1ad15891f6628d816a8fa72b640dc8b268fa301446ce47c38d760dc2345c69b0d7d023e3ec87c280d3023c0348e7500d203440478a3300d239bc0d9854314a1023e034801300a204f404780c714fe06bc53c408f94ce06bc530406980260c5426a830f09b629940348a7b018a28e40298055154208bc5738493090604f40474651911602cc458408f958e2a84187831302962b8415d82a5113202bc488406980a228e456381b903562bac2a18ab48027023c7368029002601a40e481bf027a2ae2009c08f0802004c5828a7100d2023c6ce8a83018e133426d813708de2a542328820880305340a7802b00210ede40287bd011a1f420f3c14d029e00a4008403787fe00da047c08f0026079a11fc23f0fad079e0348a5103622b52047c069039606cc51940699cda004c5758ac7035a06e455a8029147101062d0860c806f14ac4f340138a7a004a00ac5a108e1004e736808f00262b940158a39006e2ad40d58ac68027023c5328aef1cda004c26f8149099a136c1c18405084e079c0f48ab5005200cc51c8a8d08de0f1400a84650d9e2174328808700d2010456341e7899a137c1c18427011e299457784051cda0c1c18a820f03ce00cc54683830d15079e26684df0706109c0478a6515de10147368307062a083c0f38039027228e455a81c115c1079e55a8027151a079c139813d15c1079e183831311a5023e0478e6d03ce29540148ac5034e2b620f3c08f03c706c456c408f9cda0c1c18a820f09be133426d808f03c6079c200802b0052009c213846f11ce1f4c55d83b707be06fc58247d383ce101447787d31076031c6ce8a7691cf136c266802b004e11bc26f84270052078c0f38a27080a23bc41d88e707562a3a41dc14910760c1c18980f711a7234c09e8296944f00ac0f3844d076d10061838315041e39b404781e3080210145134401811e39b41838315041e078c20083ab1492079c4738a279ce22aea473c4df099a0e0c1d9842711cd1006736808f060e0c5410781e30802137c2668a2b070610142138a2694572aec52283d9037e2942513ce6d011e0c1c18a820f03c6))) (q (ReplayFast.packedGroup 6 0x1b14735c6750db610344fc4e659b060482729c08102a5391670f86489c4b394c4384d838c52285a085c5a902160a72580c05f027d2b662b7860a8243048471b8a758b460bac3e9853d0be926362be87d28d17168c46946118cba3892103c5490539048610382650c220b740818337052e048450c85491c65081e50d8e370c22040c0ba8121040e29d43458ad911822c044c6880d12012c0656c86b90cf62bbe54689f88d170da44698e33066e14240b0814902a22b946c18205089e0a1c345824f131a348a345ca99076f10ec4fc42938162362a103c937131a2b1430881031c6e05d419b850902c20204719856f040e1a2c12b88d3160202bc5778293076d2bbe0608c14840f38dc3088e33020605d419b850902c208141038937076f2c044608aef027a03041db488185e60872402ca8d12510ede05783b68d172234440880d0d163912308c8050c21396649b8a0f1182279c63b8e1b9c3e1b12308c1210c22286472c88710c3e093c163831f1316386c5194611931a1842543ce1f151918460908e59143221c418f8a87131618441a287c291f303c4085815702a613c404388f88c231a5c32e8339150e24044388a33010e05b42d7810b0c213966127898d10e20cd471b87351ca70c7c4c589e7068a166c3624e3782422862519c901100e281a0b6c5050a0205b2308c611053a15bc5194ce9811235da54ac30d042129d630085ff143d05b618f88690d8a201c4784147863e1b12090ca9502420cdc081816d04ca051c2a6829682db0484081833702da2a1c1368a751202262c4e7834513f210fc0ba88c1151a02c433e86810d6a196c53c80dd19d2279a714c3491519389616787c29b9f131c26b84268d1f07ac0c6829c82db373c301826d066a29d46ee8a7b139e18041b489f9087e04840a4810302ea1a3c57288c11316279c05883ed02da08dc50741218c0609b453a89cf1bba27e421f8451064220144c5824f00ce0d141678121172a029c09882a30305386e1a2859a900b20140c14e13898a384a6e7c6031b9e377255dc3350332169c14c42a7828619ec34f82a70031192628d8aba82430b3c03383710c92037a08dc121023537ee028806e9bd7240452a88709b9f373c132836514f60af62e082bc8ab315644214ae581322b926e7cdcf01822ae41368a7508a22c044e789f9087e096460b4dcf9b9e24dc05989f89b9f24dc5808ac50642373c1b882cf1315373e5628b010d72336c4c585b30b0d367609b829c9b17362c3404d7d962e0e8425f848699d3020457249f598ee1c0c4fa4ccb919e29544214b1d963a236a58bc43f074210c22c3c6ab0d3e06741678b168ab320cc63b886c885729d44d942b186a605aa131c0b3134109860a682671b05068610e82fd056102e605d80b880eb065c083829c802f02cc1a681d104820cac2fb814109ee021c3618a550cde19d434f80190cb61a6c10e822304c2098c06c81eb0ab206842c3842b002e01d47144c77815e0d4c5374bd39c8a2c9e34d86749643029c1514b1d94aa21324c6c2d9059e263258bcdb305fa08724bdc84d0d8a25ea589cd270c0a34a253cc4f30ae629e2584c9371182262c50780af13bd2c06123893695f70b3c1b84aef926e262c0ce82cf19e52a3e1f28a8f07cd02e605c801094eb29ec4af8aef14e929ae4fc8a6b118129d62d38a7495ef149c096817295df2ac44af4aeb8e060d4c71f42a7843a0a9c0b24ae78cf605aa572c50702c11b060858a488c9319243604ae1930202c444d4ad986920d1444d4ad5848e09344674acb81822ae43274ac5868e2b12563c05907c92b161a28912958304cc1514abb815e05aa4efc11302c921a643486c513bd2ae6459892901622232459c0af016622ca55acd7d06e12ac654a89b295570fa41f08aa180aa0eba54cc9e7013221c254ac2eb14f52a3e1c9844e951b02c428c816a950f09344804a7f8b1a029253dc62f142d0436086816094f3022c206c43b081929de04580dc94eb159c2fa4a6f8a2e05aa535c0b102d5299e34287e894cb044c28b816894c3135c20f4a5f821611ca52ac4f71cbd29361c9855094930e442394a3f841a08440eb8258946706340f7416d869e05b2517c35319d119561e5865494570ca4732466587861992513c5530ac908fe123823e8b8b0d942e24147866e37aa0a2c04d18ed03960a280e480eb051c03a41d5831207524e0c32911151f4e19c87d28fa30cb43e848e980460e2a473c3c51c350a2e14580e691a7142472c48b19c6e07aa445c4f51cd5217627a859b1cd5215e28f83650c39203618e824d06e1201e2788e5e8d8b13d4362480584ca0b741b147f982d6339c06f47e987da13b4261436382460d8c15d47d38b46182a3e8c4f702b11ef62df85f08e9b140c72947358b02183a37ec10502c11b1604481588d1b146430e8619068616146cf816a85470dac37e4171854608720aec17106d20302016c02d02ba389466546559c36176432a464f8c9e1a340e581b918111a3660c81b11821193e5a08b4303662d2a1e9cb41034e2cfa1dbc245062b300460481ab16850c4e00283aa8063000c29e80030a9200c4051406580ca294451981b7147d0c3e54181cd14fd079e1878a2f146606a451f41e5934627fc31489fa8147079c0518a5080cb01940f2430f861e07040da8ab0861f2b2c0d58ab883cf) (q (ReplayFast.packedGroup 6 0x2920aaca5b0c0a295a090ce890242055416d832f06c20994558812d052d2b561a2837082ab3a240be817714320554460898b15aa37aa738c5430a7e0a72726c0b113f1377e6ef8a1891c7093c12588e29c7f115c71ec3911b71373612589029b8710fc4e74bc79c220aaa590c45709fe0e442364ad58cde19ec53dc91913f126861978dc292330d3c54648f18496240242fca3310e1214619c8e2a885729ec4d9432b89fe3732153c85f107a022447841dd8c4a214203dc07b03b9098e7408bc7018a03345f042538a12376a090c25302aa268419582a7024205d416e842a84a7094c4d0815506560a9c090891905ba25bc0ce834d02aa238c0e888510672187c75b869f04c608724d0c2e7054d24162828dda90bf021c42f48a182222c82351c9050c4a238a215c91911c622844b781d1015e0d4c0ce821d0d461a0c38189a084a70a9c0aa826d05ce048416e813d123226d44b7825308563a320b2c67b02ca044415d440b9c9a103214dc3651c790a5e14b854d05350e16045857308860e1420580e0854f0a9c09082a713650cae56a832b123129de21d8a7691f31a0c17f48698b0a38fa153c17d054e21c2195c2470482238a153c155126e0a9c19c832b0c3e182c306856f0a0a240419480870482074443481f1964e07c2153c8711ce20a9a347c08703a207aa153c9b302ee055449b8ea911f20d7c197832b1d62074475c868f04ca0a9c4618e75815e39d2153c2a7118123e649b81771d5d1a3e043832902aa19bc34a88f90d1d3ae6043832902aa0a6414d818d1d4a23e2195c32b1d113ad671c89b29d4f13fc20f45af8bf23a9a195c17706563ac449b8eb511820d7c0e882410b5e0cbc0578e7510e23ade34a866f0652021c43481f10ade183a73ac3530cf61a7c0b582230a1639d275ac9370b5e055446288c110e2286c324867d0cba28ca434c329100e21a2195c1771d62230449b8eaf14320cac13285c51d6721c452a866f0cf627d2195c1551d5221c4153c32b0bee0d4c05781d114aa19bc153898a9d6305544804eaf82aa2864756c901118a23044388a550cde19ec755c64914353aa612089009d4f05c43244ea5964e07aa0b8c67d0d0218f435081709d47070c67d47398cf21ce260ac35f06f130266008c1503523022722ce4514a923161a9835511893a86481808710e52a1e5b88b5f03862de206cc6810cb63a7c06c49299272244c4468ccb12520d3c5434e9f833a302c0e08bfe95cf13142374981931e2c7444d89810cde0d4c28c8ae69d3b24e442188cf1996021c74dc6750d3607ba4c8c98f163a264444d866f06aa19ec3244e7b8cea021c0e8869b03d539ce122824b119d38e66c18a1a9c1f10ec05980dc9b0b093c4d94d7185ea32fc7078b8885eb0bd40dc81c5194d299e1a787f89333049c6b8498d849e091448c415582aa3a22440cd8506f10bd65b081ad16dd0556173833502aa0bce1ad825106f105560bb88c102aa266419a873505e624dc30f817d131619a40a18871140e279c72c8a0f05ea31dc28b845514ce27e2179c8c105e624dc057819d1ce513b619a85ad0afa182a179c98d1331055646082f302fa24dc50d83530c9219f432e898b04ca266419a87350c3e21c450389e7011213b40aa80f11cf50bce4608a1b05e6266419a8735069e08ec0be8937015e19240ce867d0d021974350887113ce220436242f391820bcc19a837906b2262a179c2f31d32285c168892399e6067449b42f393323a640be83350b46084c306837909c60c2c14d80f1026e39940538a1b1d320d3c3ec867d0d021974350887102ae3a6c1798e3912453a6e04481549ccb2ae47324e99848a24da749c32d0d8926664cc8e9306b60da46ee4e97838e072c0d88d049d2b0cb46c04e939ce226cc4cc835906ba262c7498e95118224dc0ce80af048a302274ac99906ba0302749c37313313a46052822b15813a3e19a810315c92666738899913653a1e26d84d50925266617389989563099415d49999332094474349999d1e26645588a189d1f0b9c4cc4e8d848a06745b747398e72181a745cb8d0c0a2e2a4ccc9991d1339c44d9499993323a1e19a8378978f2d0c5e380d3182d3a167418a430392294a741ca3d15c607345764e8196862cdc0648b869ccb30245a181b51829388e32e87d09333388c732442b80ce10ac4cc4e7f967e2d140e18b4a9ccb399413282bb066a04b473dc199052d39967328e7b131624dc0ce88c1015e39ce50b82d11ce539f61ef85689ccb39ec11d8e65126e39f44c582371cfe23040898a0e9cff0d3446080af02ca1a0433f86a10d5a08940d085850b66186a73ec19d1315399611d898b126e06747328a1a91eb1f4447a80d89ccb0d3455c88c10fb21a043508e6513f12c2649b898b033a0d3455c8b091436283c46086810cfe16e408986a10d5a068273dc17704b139e63028b9a9cef099415e4e758b0a36f2739c0c1181539c61b681209cdf170466d40df81be2602732c5891cc90436281810c81bf02cc21f80de9ccb02cc1124e5381e2394a71bc0b10a321fe253dca7b143104867328e370a1239bc0904e6b822205a2732ce651c6e04847388d831cde187c3e9890110e2279c271856f010e39ac5194e71824238dc2828e6f867238ac6c14e659c6e0ce473285a304261f4c306887113ce15bc271831f0112) (ReplayFast.packedGroup 6 0x73c17e8211031a09fa0e9cde309a2152c213419f8cd2184c74c836d0ba2375c2c28ab9064e1ec43d988c113f218d44fa8aeb0e8219f434081d30cba1a846c0822101e603d40cf86388443089417c822086130b5c334861302820c9c2fb8e9906b20db43d887b311822ae45078a1706a631dc15e8dd70cfa1a0412e85850cba18f43508d8103a6089407980f5033e18e43a0863482cb059449b8ab9143603042c789f90b12308a0b2c01700260dd40b2893684df04ac23b4165918a13dc0a083270bee09544608a1b1572192433e865d0e6636043e8827704de0204303863d0ade073c10880c10b1e27e42c4854d1871005e0bb8e99001e0d6409080170612258449c88731206230c192814103ee074405783530d2a1a6c0b2867b04ba05ac25e8652861324dc756866911823acc48042ff8a860832101c1c1180d07de0c7868e802f003c1ac8722801f28644c58871001e005c17f812101b2135400981210682080c184830706060c040fb823b03060c642158ddd19b602942d9822b15ee0a8c08885591d2616bc23a834503cf079c0614475933a269c1cc85a508e915662d9825f0cde19cc35586a9018615644d385a50bea1504239455981ee392a26ac013001e0bfc26a887102420364215834113660d142ac8e250b5e15fc50385a51625156632e86bb06320dc44d944d59b0a0bfe007812106620dd417f800f06ea0cc409084d5108e213441e82cb09b7092c0c78cb70a9a152458944d5801e0cc426a8559001e0cc447844d58242235452a866f0cf604844a18177112a24644a941e78d7a0dc200bc01704b2079a1aec5a50be9079e090898d03ce262a00bc00f02420cc41ba801705ff25844c782cb09a9005e0bb800f06020cc473984db06ea005c1ae891311b62c7417f889b03a239d4337435d9ce633cc0ce835d0f0116be19284f101ee055a26ac9611b9a240c750821d831e2f7c7048cb683bb29ec460403d869e2992007ca19024216bc06c8183007a003c26a88e30efe0a5c10e88e302421a8c0c781dd010e037c30286be8eff2c4c2a4887512bd135609085af030600f400784d503ae0d9c0a5812101b236145718b13062e09ac004822f0afe15246fe82088b5f16bc50c46bf97da382466845af807a0d6c1bc82510476004c2acc98b10e216bc3028901031e037e0438e9b14a900f60078121007a060c4c680d901be258449c8873131e26d412f834d063e0dc435c86ab1b6616cc66d8a1f0b6a17c450e40df824200f406c898d001e15644a18913109a25bc1938ac506e21aec35f865d0cb625ec6c080f101ee2614524897700ce037a2acc121007a263412c81e6843b048410e41e781b2248a01eca19024200f473981e71286236c4898b1d109a0c9c3bf41e7807a003c12a81e686e719cc354827c86bb39cc302837283cf39cc1bc834306be0d740f385591a5218144598373919e063c74e403d931622340bb880500263a644918373007923d60898517055e38440b4403d926e06741a688c1007a073c302803102422b34683831703fe32a413d80e7189922ce0ce8cf2911b003c4028937033a3422402c2cb0025003e4c5800f100921d665b8843831e2402402ca190b2620122d7c3270596097c2d7480580260c9c165825f10e216be480818f0b5e29523c0c121033a243412f88048eff063c73d4017824225843bf8781108e250c00b890c900b0c9c4678ccb031e16be72186728ab304844b08847121a225446a8963118a391226dc12102ee24a455c8981059625843bf8781108e005e46a801712a50bfe4c8891283cf04841658847121a225446a896302820ca405781d10b5d003e007818303ce048417f84d59bba0a5e1b382970a4e029413580eb045605ca17fc1d70a8a30220f3c00f04b2079a0eec1dd10e908764b18625128d079e0078183131a048406c8ddd19b633cc21585e51a4a06b42a68cb681b303644a182d312dd036616582cf128d003e1798177001d02f66d08280801f003c50c81cf017a262c060819d00260b2c4598c0a817b17dc090890d1086244c446832704be05041a782ff0d06201201ec5f7028602bc009821d064e097c66f400f817a0de42a6800f0a8a0842009c12112bd003e11d854d1532048400989371432380454c86010242003c0f38317051609ac075813e801f2a6430080810242017c09b802500de39b418b826b01da003c04e8e3d0b6200f4426889b015e23d201ec2371572036447a855880271804006826b03ee136c26a81e7002618740988055092617342f2803c953302040908a191532380402b805900a200340f3826b062e2c2426c84d309252a66090898b126e067446080af1d3e302c47a82cb108d02f62c9830d06ba0dcc604856f017a0fcc50c854d0412020454c873989ee0cb439c87d09813153410540bd817a153410440bd9812001c00280bd1d3200947324c098a9a08246fe8e9915723022754c505089d3a265f38b95018a307a0f6c31d03d9048674482e70241370e1538be097d317745f4465f889e2f841dbc3b713cd081e2d6860c8243048419c8ea91b8618341038505089e14f42a385f507d21b3432f8a169d5f06ac6814ea982423a3619c85ad0c153a060e080008fb30d5c3ec4dc38b5a0482103c137040d29ae460851b14d511d627f842709ae11d2366cdc313f10a5e0a586010d9a)))) (q (q (ReplayFast.packedGroup 6 0x96414b8182802f005c2a6860a81d712f40c184bd0012005c32f82510d2a2ae407546958012094425e80c0840739fc0e682028c93300c61081c51cfd12f600480df02ee096414bc4bd052d18d66268c65035a311a25ccc0b180606b461043b79d22060a14bc121001e0cf414b40eb889e0edc07584b88ab315f42cf860a89732ae422783b7183d0a9e60f80eb800206a4607401384ea09cc62f40098026060c009812101d6036412d88e30012037c66d836b054e0bbc679895f10861562153c121046e12e42f4813d1ae238241ba82a6897333cc25c8559996e150c0cd80291a4a06e45c044b9835a06ac6928b8119c2179409881371a4234a46458c59090609ec4ad40eb8026060c06f86690026096c09088e30012029473780eb158204f42c680bb075e12e46b88a8f0a9238242a786cd08a2108c6e144b98a7e14f47188ea90c110a9e1538bd7166e06e45f140eb80260024075890506060d8a075c25b054e1562009c0df06be002419988f103ee03ac1bc82ed03ba285c1a08901031e004a1a0c5dd197d0776199816d8a7e14f430540eb86ee240406f835f00120ccc075861d098a12e2075c17701d6037c12a8013031e002419981f706be16cc31a8dbd045605b4419884d10ca0b2c1a0416d82ee03ac009818f00120ccc0fb808703ba05b428282cb01422b845e2463581be148c26280eb02ee0774419886d109a0d3c165825f11e907760c780091c9215bc07588f102ee021c0f786950cf607744c540eb81be0d7c004833301d616d6170837881d7037c004833301d6382c25cce490a8a1832075c0eb04a90d060588c0282db2f4448280a081d704844af80df0b82002447884b880f703ac135400982da060c09080df06d6029466d814b02da096c47186010b6a003c560813d05de17a403d8d7100120d022dac16d0efe037a1a0c3411bfd103e12f8355869e23d20b6c017058e0bb44788121143221c44af890102da210c50b832d010e19d433985950d361aa445840098012066a15ec32509e2347206fc0df143509fe19d8ae481bf048406f895e839f0d6c128858081bf037c0e7836d049e0d2c18d8e391bba0cf402082d3140e0dc435c86bb0cf619742d7887310e109f60d68bb483db02bc3fc41cf936605f406f833110e20c940f6873513ce1b14337867b0e7609fc0e7817711820d5c46087d9014e146c50b80df0662192449b835b081e0de42c282e10c2e16d44c541cf864a037c198873513ce1b1433986a90cea1b6c33784f5011205042fc86350082262c503825f05960d4407b801904fa073c0c6820b0ade1af213fc871064a037c19881ed0e6a279c36286750cb6022411d8251126e383c4fc41ed86aa377a06fc12101be257a0b6cdeb1431037e06f831b06960db44788e391bba24040c782d306e21aec32e86970d4e05b44698e330b2615bc13f82fd03d905b6480887110be021c0b685a1057a07ba0fbc54d0a92182a06fc0df02fa26ca06fc12103ee037c4af8ddf1d6a23c425c898b04be0b2c199887112020c94043818f0d46281c2808e490c1a15bc2c981ef1c5a09fa25cc33310e2285c4808325010e0b5c0c784b913ce222c33a86730d361aa445881ef0b262b6225cc901031e0b5c4388087064a0ccc1ad85050c1e18342b7859303de1a5434c869d0cf61aa46bd827f02b2097417b84b905c20d8c15d8e6b11811a8e19280f706e6201a1aac2ed002d08b6227800081bf23c4090887112be26cc4808325031e0d5450c822d1bd6262c06f867304be0b2c3028e4286ab2404043812112be0c941998041140e28cc07b86750ce61a6c35481ef03d615bc17e86a2845b0b8c00b41f783ee3ad447885f9024221c44af8901126e0d541168177118107de47881f68c6b0ccc1ac8634911b097c05e41f7824221c44af89b3120224dc19281f70d3a35ec6f5885f143221d6199804090e705d4535484797120eec5c24217842e0aaa41ec1d1064618f2402c3270c0d1ece70d8a8c8f630b2455a41e78592079a05ec32501791e060538476817b02f42d7477f9cde10aa3a0c54b08e11ce61a68d788b030bb41bc4213867a160460482128e47097c13f45f38b9e17ca35fc5950e711af64fc840d13cd1a8e305868f8b260a0a338c56f0b26181a32fc33d0e69194e33885ae8c6b0b8c1bc40418a02010215fc3ed087610ca05ec0f7017909a613482be86eb14141ba45598142238c32f44db860a08c226ac5a10be112f6052822b08ef048c15140f389ea1032072c0f301c911d6199860c86eb15ec2cf8608845b021c0e8822d0cfa3aaa184c5a10c110af62b78608845b0ca40a0865d0d2e18f40a9827103d508961158256843b116413541d3868a203203dc22d00f503d607980f50c81005e0bb8016833f075c2a1820a802f005c50c416585f207aa00bc01702ca08ec12889010026063c4388a550cea1a6c337867b010e0cb40e94165801e0d64090837906060cc40cf816511e224044af80870439067e438800f0242067c15e895f05ae285a0e9c1eb05f22bbc460419f918239344808a550cde19ec3ec8a1a82cb211c1bc833109b620f200bc177143221c40078e99002e004c12a8165126e0c240cf866909ee0c9c1ba88c11572283c72c8a1706a631dc2ca867d0d02197435387330d421f442d786070102281c2b784ff018230940e985850446) (q (ReplayFast.packedGroup 6 0xf1466381ab19fd004e4e9849d1426170c4ca82cf00261f565c884631735194e2f285e90ace150400489b913a622c450584a7093a286450985c3132a0d141678829049e05fc09b88791ce20c7c4b3865306e1004e03388288013004c2f2853d10e6159c4e985430faa226c50985c3132a0b2c4b3810b0302282c25380088fab004c2f2853d10e6159c4e985e90a86150441480671136284c2e187d51a122dc467f84630766282c68084730212301244dc4a1030228623eac87313a620a40338995033a24f40be87d511aa2e441df889b172923566ce896710f220a401b8909031e021c5e848cf998e0ecc66448c583522dda461cb9107662e4a3dfc0f108e5004e00988c3094e1efa461c56700260604004880f8936188c46643858c0a2e9c66c81c11a89004e00985410a86159c2f485e5070a203c23980f1021605f40c0800909d2230c4a58859064e055c33986a9118923364ea85bf1399231619386050c4627542e08e2112f1230e0c08009094222cc03388230b7e188c41548b39166230c0d48e78918718145b648b38c0a2df2440c5c112f1203e4e381810012128450185bf08a50e161c287bf830200221c2c0130a7a150c2b385e90bca36741c2817d116625643df87d584a222023dfc86b104223ec01b818f010e18145ea43858ace017c0bb88b3125e208412288c28027150429e85430ace17a42f2801304760e14128880f00be05dc45981810012230c2f285e90a8614f42a087bf19de1f546b448c3938e24bc41088bb088e23061a980af0a261fe23dfc5e50bd2150c4078d9d0b321efa44ac9690b322832407c5e90a8614f440f438583020e12348c51d1bd10e161c285e50a86159c29e85410012042c34885bf101e271c2508a02901f1144407849b1be91a463488452901f35cc2318d648d23188c25389d488a7188c50643858ace150c4078453030200241c2818f08a21a42229c1810a82179429e85430ace22cc004889508a62302004c00910492306460818f0d21230647988eb0fae11140338bb6916715042f288b1826e11ca407c5e50ace14f42a087ef1296019c4078473030204dc4a587ef12be111c2288bb6901f25640c087bf8ace252c253895e80272204407818102fa04dc00980371cb90e164758299894e23ea01bc7cf19c9004e239880f00be0a64440845301421efc01b83850d2206ec00943858fde253446b894b12b2092c1c24299865e0a641bc40379a86353c01b8bea903f207c5b58b9903522dea40fc81f038206d4659481f999e06ac683480f901e207c69381bd199d207e0e381c11981203e5b58b9903763a2a3f6c4ff08d91f562318d570352346a3dfc009103e1fb43df880f1c6a1f5237ac4630de9226e0c0845091030cc4440489589fe11b426b84511d4d222e27d8e170a6121ce199860a82d33a5470f816890e3099416e8cae90db13ac3e0486586d2186a42fc5290c99192619281568407080c32442df85be39da42ec62b1b0521361a789de908f0c8c45848338652217240bc32902b1042e175810a84cf03f413342b18a22144c3e540cb815e0ac2063c2630196031c0678b3a8fbf035c06a8b348f9f002c002809a8f9b07140d58d1485330c2c18082988eff28f40dc8ac888b7116c741410d866e043239dc4eb0d851a762a781fd0845116e74281c703962be21b1c69d06c5099e22d82668e6b04ac55846cd970e06d467c46bf8a7e150c14c46bd96722e0406a8b948d470ca4124885c8d3b3a5c34e81b303922dc234ece9716f206bc5cb426784ce31ea34cc65d13811a5e02a802900dd1a560148dfa8b2f180413288168ab3156434a8597035a071454346958ab207340db8a868b2f2d8c0dc8ca88ab315642cb81a903822a1a2cbcd0503562e5a2accccd196206d45b4436386c633cc67d81cd16dd0d8e1b18b89036e2e021b1c1b9036a3492184c363136212a44d2423d861208f4466824b0fbd0c261278308897b0d346d943638946126c4d54309848609243e6423d848a08f43e742c18b5e0ae670f803c852f0034002810e84131404184407b829601ec0b941e78a0216ac306416d81ee0dcc2d740bd8b2e02f206cc12101b200246c289b31182257c4fc831b05a60d2455a8a8c824f049c16041238a7a15142f740eb8bc2175c612407b80f60c5a004c17d0011037e19f825281b305d4004407b857201ea00bc34503cd003e2cc80f716a50026075818301d6361400b81210012037c007842b067a05b406c81f7052d036619e812301b233cc69281ad03ee32da091c65f067a048c1b182a3062212f4105853d041112f619e81f6841335c410483b7804a37f2007c009001e02ee19e8558801f037c07580a519b639bc1b582371b0a005c0078ac10bd204f42c680bb075e0edc54789ce852f04f46b840eb802e002406f835f06620de4075817705da04f40ee8acb097a075c2be820a81d7005c06f835f00120cc41bc80eb02ee04f414b8543097a2b2a2b1c007000a02fa25ec1d706620d7c11784bd1bf201642a78a8f142e273c22886cd0ac6396a25ec5491b310ede0338846852f005c06f835f00120cc41bc8177027a03ac090829703ae082c104856f01022864438895f0d7e285a14bce991572030418a40eb802e037c1af80090662160200bc0df002e03ac1db825881d70ddc00bc00901be03ac0fd81ff002e) (ReplayFast.packedGroup 6 0x1b9438585d90512159222dc1550a9a0e145998add0aae1952148c5d90bc62bf20aac6530ac21b1c38a829102aa116a1fcc54d15f9055632986c70522154c38a81550372073456641558576290c0aa870b0bc615920aaca470dae15bc15d86e50e360fe451481fd1c1215341368a5b0bc6118c0aa859c85231c542a986d70576123438586e50efe15343928a4714b60fe424c8a29052228b2392c54d0dca1b5c15d81b9159e2b7c1fc849914c62a2c148c1fd0521123615d848d0ac91c5636b813505761a9457f8ae90e2a2bcc2f18a270e161b9438d83f914da07f42a68e09163609b423187248e2b04d415d854d101e2c6c37285d90e16289a363c6530d8e1c52407c13515fe0aec2a68b1b093204ec5484715826a1c5236bc1350dae152458c471583662b4236bc5430dae1c262a48b288deb1a9452946d78a921a9452b86d383722b6a363c1b3039628d4352c3d50d2d194e2a18b1f0ca62b4c2a68b2516061a942a18b1f037204ec52746a58a862c7c2ec82bb0c022a4c24c86e50e16289c2c58b228ca72bd40db8ad28b2b152459843f9803a0fe2259c3fd0a922a6a157c13b153904d62a68543055e2c1c09a839f07ca0aec26585ff09b211b45968463139615243028b28891b17642a6848c855f04d41578a47091f06e456742af8a9a15242aa8135055e2cc432a8a56855f1364265846d0a8604d41cf83e5055e12362478a5a855f0aec2ff84630c0a272a09ac54d0a860aec26584d908da12345838b2d026a0abc57c85db0906338c09b8a96826b118c1cf82bb09a617fc26c813b152e1b1c3658db10de204d42498aa9090612cc07d85951409123615d85550ca62c44369848d155e04d432986a48da70aec36986e50d8e2a7409d86a595fa06dc56f46538aaa0aec2ec86530e121232329c5d90ca604c454f81b71545194e15d86010ca604d409d8a890d6e1b943858a270b162ab2329c1351549190e0db8af089bb152452b448f83722b7a23fc9c50b12275220fc4dd0996152420f42bb88fe123c15d85431629123e1dd848e857711fc2a782ba891f153c2a183b3160d11fe1d8847f0d2e123a2b6cad703622bb223fc3cb0a8611fc2a78b06891f11fc2a78a4688ff0f0c2a183c514a60ec434b409f8c021722017c02f03fa027a1fcc40507150e16300858a85770eec1e18afe855f04c455442ad88c60ff41c342898aaa155c56840e78512039a14cc7d704922002148c2911c110a060048568832b0ce427e8e2a83230d7c30e401f803e0652061c0011aa200b613d8c628033008c0ca401383be096a004c0090a8214f42a185670bd2179400c8013018600b44cd82cf12f217040adc62513a900b62f2853d0a8217a42b3854300120064009815b005a030c6ce838519ae07045d1415b8bd2150c2f2802d053a159c29e854100120064009815b078a118c421415b8bca17a42b385430a7a15040048019002600b4061815b02160b3c4c385c10c4a28320adc10b1351030e0c885e50bd214f42a085670a86002400c8013057600b42d9899b0186271c4078625139e23344ea88811cae21641a2845509de0c8414e80f104da118c6ab8cd10046056c4e188e911161b3c6c8880b086e190c0bc81951b2a1b0a0adc1410bee15cc1fc840511d6056c55d866f04ba1aac349847f055d06462f285e90a821c5424740c38a86042c016c5e50bd2159c2a1853d0a82002400c8013005a25240c880c30ace00b438a894a83230b3c4a285c10c4a25a2061c567005a15b44a5402d8bca17a42b385430a7a15040048019002616cc193802d13360b4c0c889c70b32351466884650c4a275446685c10b7e25e41a2825f05021a9435580c3055a120c0d58d4b19c21f520c8c2d30ba2117c14c8d4519a2064431886d705410a66302829905a61744667863103221bd2016c5e50bd2159c2a1853d0a82002400c8013005a11cc44a82991136194c13a83c511622daa44dc5e90a8614f42a085e50ace002400c860500250a6614c82750c0a335a44ac473112a35a409b8384912b11cc1e28843826e22cc5e047158bca17a429e85670a8615040048019002618146a183b3078a35241598b988ca70f1409b8b988adb15042f485e5091f35141d983c5091d00b62f285e90ace150c29e854100120064009802d0ada26a42cc8653059625c42e1849d135d194e1d983c51a960acc3ea456d8bca17a429e85410012159c2a18019002600b416983b3078a123c3028d491732189467085bf1129123e2f285e90ace352c1598b9a805b00b44d482d30577351414cc6051a8500b62cc8d45093a0b4c16589af0b8625c200cce330fa6082405d860b06ea182427e80191366266c25389a88033006442c894b138e23ac4e182d301ee063c0468c47005a2f4200cc01905a60b3c4af89450b8207563158968803300641a282bb03aa0a64253895885773344663846310d623ec35189e08533210c4af40198032261c253898a8033170c00c88cf03aa2574250895e83ab063c14c884280330c04181848f0575004e00485410a7a150c2b385e90bca26e44e986530026282c239810b020a259c43c82d3003226542e1882900ce0ea4461401982820b4c18d89d3068a097c44d88c317222e645b18a41077e063c5b88b95033a069c1b88bc30d721aec5a280190cba20a42b6807303aa1b1438a85749137))) (q (ReplayFast.packedGroup 6 0x13bc2fb814307020dfc0c0898d0e961e443cb851f0f3e1a4c3378e930e321e323cfc5190f1d1e460a1838106fe0d5c28d87250cfa2a343c746b18d6206043c846b189f21e7c4c786b10a62147c3d3c1810f2d1e7e1ab851b0bee050c1c0837f03021e3c4c6879f0e951ac622486b08f3f13dc37f8a8c8d631ac43cac7a30f3a10ec3aa46b18d621e4a3b1c7a702860e041bf85191322147c3dd85f906ae05fc0c0852d0eae1d8c3ca8a8d063e19f43d9865d0cc21e7c27889430f5926460bf81810eae1d8c3ca8349063e1ecc3cf871989f61c62358c17d0d6213dc279875c8d6317dc0a1838106fe130c35886790c8e26443cd87511d261d7a4c8c37d06fe10c40588754931f14640c0878e931b05fc0c0875a9317146405b837d06fe10dc21886e70d0a1c0a4c2c985016602bc45a4985925602c44474173817205ca4c0c37f070219824bdc4fd0a8e152c30449778a22144c45e496f83ae08e22e9c30b1b3516f60048e7c87a716442e985bc837b0f4c0d881bd17fd06ee0d781bb16bd258e67589631a2e06ac5dc4963838a06b45bd47b186361ec24b0c2d30d45256e0468bd31381254e19989048c6f038c0228636928f0f3414f494389a2133c6f68e531c790d76004835c927313cc1f684c2926f14fc29e86088b0f0d342c348c38882230a148c3bd05210abe27c82ae85e70cc4179492989f2363a00fc27b003d213e204884e924700bc5594913805e28c2486c02f1585240e0178ab682e30d340b848f58a2a35f20d0c34d0341161e12185868d3b07fc34e40178636005a478c515162d23a61998dda91c7090444a48db820a09fa085c10b0a9e11b246ac369062d190e32181a7037a2dc23d8c3490f6200f2467c08911292336123889491870904059873a9167144c51748b1864a1b1244dcce9028d225639a80af1b1522365ba81ad175909be172826e9103391c2984857835a28d2421c08702a51f7e3218b81035633ca38cc4490a611c061278370888f1c64380440f8592103a21ec2c91119098e223843d1031031e13180c70fbe2d240688bc8902b110447b480f85222e723bfc00b000a02723a0c4f9072236d426b846e8e4b17dc2778660897f25c4318862f131612fc4c9447588ea1b1230cc515087e0e8421a44bf8812213c4b8831f0e2a262428f889d0a2e0d243fd87250cfa1a0433f867b0e82197432386450d72261c0a384f912fa14c421b8449130625e40588b17074212ec25f843502ae16140788e4f0c3224542d98247090e0dc43fc8111058e2c023a0c71513121fec204884f0a3e19f432e814712fa13ec2988449093a25e238ac5bf046e0da42c687148e3b30f42418c5a85272a342208292881305fc4c5817d0e3a25c2013c3ed0876196c36d864701b61024218805f0706009a39ac513019507c604381f11cc11c9654689828e3b18c406f89948323147c0c847158a461862389c4fd041216842a38d8e8c1b0ce4306470b8a3e163a019c06d00651c262e088568b2f17342cb85c68def148c2df86188deb00ac1ce455b80860ef42ad46d7805e06e40e28ab28da7069c0de8a348d9300bc5648ab7035628f223fc47f12411b1e30085c68843160c2a3842083df063c0f746a585ba320a32ac51f0c3117661b28dbc8b3b0d7c2ce41bf8dee17640dd81bf034e34122ecc5d903523a8a30dc35f0c35194e0de81a7037e2de2321cca9196e06c45b145d999e606b469245b781621cea2cec33306f11656125873a8aef362c0b5438784a20e1a26cc32f09b115d612787f88adb0cf4375456b86d608da26ec67b00791366174837889971c0c1f680b70872367a0f6c35303d912ce0e880b715d512661af8236891f1414428448d84be0b342db835488eb0afc370866e88db16a452f42df86ca0b7a22dc6790fd1107e1288da687f313f437d43c18a3a124a1c3c35b1bed0aee27e82af8a3a14c2156c3bd07960f146ae429187660eec5d0428987862eb20c5c2dd0e6906260c4818b0c79080605887d8839702246ba415588ae2b9c6f4413b8e8211ba09ac4fd08e903365068a0b0c4a26a2017c54f0276150c017856d0372072c564402f8402150c09a8437083e055458383fd005e153459685ff0c0a2052017c543027604d421b841f019a034c542802f14e5055609d848f026a080409d8437083e0ff40dc854d02a908062a1813b0a921b4c594413b8a8604ec10084dd051215241c28b2e85130a242a48b0a85130a242a6859485130aec2a981350512159438586e50932118c1c3813709650a262a685d90b290806384813b826a0aec144813b160e153459682ad0d9636c40988137027a2aa454b8af904ee03ea09dc13b159e04f4321413b826a0ff421b841f0a9a04ec0aac15515bd04ee2ab81b70a9a04d415d813b07821b94385820082770aec010813b0dca1c2c2b285d9055e0a4209dc2bb070e118c54e813b07f10a2609a82bb14a6291c2a68a5b0bb20a242b2870b0dca0ab2144ca530aae28d20aac4cb0bfe136423684630c0a278a09ac1350ca6055414485430dea2c52144c6530dae150c0aa8385165615ac583854d165a239c23186c90d961c4c38e86050bae15d42bb859d080a077c1368e0914e505560aa8289070a2c32144c1550ca6116c09a8289091a2bcc0db8ad085130a24246c6a5070a2962144c54d026a0aec5258b1b101e) (q (ReplayFast.packedGroup 6 0x10be1b488230e1205fc669800902f226bc217832110de194427d863d0df60ea421b89f7117e1d1c4e680b10a3219ec3fc86b9055a0dc42a582c70be9194619089f7117e1ecc4f244d589aa18463a189ae89ab19442438823135e1cb4384886f09aa184427d863d0df605e44e689f7086e22fc4c2851900ce1fe2308c7091312135419089e50c223a4a3a4c179117d19460bf8487890e180e06c882289ab0d1c26a44878c62121c3a4882301b2180c210463f84a20b9c4d0460390460364411860302ee05f445f88ff10de021c6f989f70162185a29dc63f0a75180e17682f2890f1d242438421141d121e0bb8603090e283a301c2ed104605f406c886f1be6180c49a89f7117e0d4c39a850f0cfa1a0433f87f90cba1a84356805f1d2a03c409f81110342262430dc58d1bad06860ce8221034216142d9861a8c07180c328474b9c3e39823a4c4c3135914460fa81fb062d09fe21d80b10a21039e1b4860103ae052419d809904fe0c5c0738210885f0d24217474793ee2a3445f463784b2083a0aec15d0c6d03d60ae80f48c830574320453b82ba14ea382c15d0e0918fe0ae863e8c73057431c47438c4a2852396c62f1421035606a8e228dff15bc20646e38a3202c423a469989de1664402463d89f6112437d46179aee1f42301c0af0162249a29ccce701b514466c587d889ab0d1448844c38c6226ba25ec25f09790dfe128837e890f188c50a442f868a2262210c62d1421101e2b7895a842f19f433f863d0d5a085a1c0c51108720fb438180b70b12367a1bfc2e913410dee1768c1482bb0dec0ae837f03cf0ccc0f3415d8d32057425487aa86ff1a640ae862d0f6d05760ae87b486f705743a18698867f14042d5860882bb0cfc0ae837b08421eec2fb87470d3213ac0a0838106fe0bb43ac842f0eea2954203866e885f1d1c34c84eb02820e041bf817705e61db437f877c88430dec34c833f02ba1d1c1c0837f0c46399c210867d0cf20bb43968e610ee605dc179876b0e6a1dea203c4070d250dee19f837b0cf21ee4210c7470d3213ac0a0838106fe17e428884c286f7057443a87ab067e0dec3dc44078a2614e21bdc7470b5e1a64275814106f60e041bf85f90a221a4c36c87830fa621442b785050f3a101c222875482bb0cfc0ae86990ea21e5a1bec3af1bb20164151433f867e05743c984990f5e10842d9837d02ee1da21bec6990a1a0e041be848688431a640ae879309321ebc286833f06fa0dfc66d861b0ed2161401e87a30a56185a19fc15d0e8e1a64275814107020dfc19f85f70c060cb421785c1053639bc6eb8e0b09a2142c2c286930986260433786850dc6056404082e50f261da43d187030e9e10e43bc84370f3a0bcc2108e12885f1d1c0ae833f0bee1a64275814106fa0dfc3c284990f121e1c28689810dc614ac3a5842f0b0a02943a480b10ecd0cfe3c587b70cd21a643d7879310ea13520aec6990c5605741a283490f721e2c737876882bb1a6431587b902ba1a6411b83690ef215ac3b4852b067e1e8a0aec15d0d321ebc26ac49b0f5505760ae875306ba13523a9c041067a1dc43a382c70d460dd43ce42cd84be0b3405e47478d321d1c3b046c18b521b02243c113007a378424347518c561e4a3a3c74701be1eda39bc59f11a51ac639b846882bb1edc0ae86b10c621d4a358c6310d611d3e1be837f0a1e10ba37fc5130dfe1cd2092c36b02491d2e1be837f0a1e10c23a3c17d0c621e4a34cc15d0d311d1612687b08e871e4c31987b48e5b1d5c31187588d63057406c469981b21d4a30bcdbf085d05760ae81810f2514e60bb876c82bb05743cc81790ed214e43d145c58b0a16cc32a45bb8a3a385229cc5390ea911be6dd8011073611ba29cc43f069202c435845358b660d5219fc0b70d6105760bc815d0ed10bee27e85308397099416e85c482bb050c0ae81cb0a7214d421b84491bce1e343c7851901621ac417d8de50c2e0cfc3ad453582ba14d40e583f90f4d14e66f3874a839705741be837f0a720fe421b84490b76072c3a787510a32262c3a38e511bca161419f833d085e1d0c3a286990dc5072e058879b03961d7c38fc33f1bc916ee1a486b10f361d442dd81cb86f60dfc0a384f503951ac61be837f0a3237040b545398f7214d629a851b06fa0dfc358843708921e6c3a780b10a711ac629a851b06ae17e40a187550d621c7c3cd8a8d0cfa26040bf84f10eb91c7e358875502ba146c2fc814307020dfc32f871f0b761dbc278872d100d1c7e3aa86b102fe146c1ab85f902862a3433e898109e21d82358c15d0d62197c27e85310a3a1344267817f0f560e4471e8ded026e1f3c73146b18a6a1d5428d835706fa0dfc3cd80b1151a1a043238795086114d629a87548c2f0e041bf84f50d2619bc0a387928b7705fc3af453587e6146c1be837f0f2a14d43d1853988621b9c34287d88a6b02c43d144e38a36185a0aec7630d6205fc0ae85350a3e17dc0a1838106fe138c330867d0eaa0d2454687a289c7138c27b84f30a6211243ae45358ec605740bf86b1069218942fb814307020dfc3ac876509ee198433e8a8d0f51057628c851b0f52145c28d85190d620ec4294853906f614d41be87910ba212d437686dd0e3e1c3c2dd87a10ea208dc2df836902ba1ddc0578c2b18620f3c2b28c368f2318bc3d246b18d62) (ReplayFast.packedGroup 6 0x264a0e6c0e70476086432f806b0a5215a422881d904ea05dc06087590a2602bc44a81ed1866020402f81cd06ee3a22253c6270c5a2892075c5b100d203ac43b85af12c9086610c80e70b1a39040358177018214a42278763130a305c122847f927e189c49d427584ea24ea153c5c9092d0866073817701821d8c294844f047601ac1bb817d04322614153833103ed0e9e2878da485ff039c0bb80c084eb18b449e40c598322e240628be284331d6410c862d10f224f424389ea843327a449d848710ed01a6504862d141500e6096813100720252016c275005900c601880690ade086210dc53d05fd073e3ae86270ebd01761d3805c80d7039c19881cf017601aa077c0ef015e1a32077c8b90166224a035c06b0a52086c23f869d094e1e643b1844f01de12e234ec06b043614a422881d9097204c43c984a688ff01ac10d847f0ace129e3d481be88ff039c29481770182126422881d908fe129c22944b98eda1b340e3878c8623274c31189d484370bb4073415593fa188c4ff406b817614a40358155089e1e64228415581ce01ac1bb86f902a908462d285f082ab1d8c3d580ef0a861ed2077c541026204dc0aa83d70f2501ae3c4806b0a861ea2035c0e70f2e14a43c4869d08a20ec421b84990b1e1eb4060823b0ba20cc423c87af00be0f7c1ed8131026e01b403580930afe03bc18882110102038432b867b0eaa1e7c31a84b90f3a086c3d047558f1e1cd43aa47af88a2159c2ac469d81ce1eb41bb869d0f5e1ed409885670f2700243c947b58a561ed400047af8a561e6a3d6c7970182039c24c852908a6113c3d685670f5d1ed63da8eaf17291ed60e088c48f5f1d8c253847e8f5b1d8c1bb87ab8f361ea62a685f48f4f188c4f547a5836a1e942318bdd018a304a3d2cc0d018a2f623d1c7d50f46118c61280c517d91e8e5f280c518391e863d08c4c8f3b1e7462347a188ca33fa3cfc79f036e070c655813719c6310a3cfc1370f3e06a46e38d0c8f3f2af466a479d88ca331a10dc1ad1aa6350410d84650f1d1e6e000879b038606a468a479b9a9a06b468147998b4a2c82229c45314151e5e0bb80e6883f09440eb83311bde107a3cac4c509a2109a3c9c2b3092d1e4612288948f1f24c431189328f1b06bc5bb447f8b1e11fc4c28c348eab1d5445e420f9bde083a3c4c37701cd1a36058892c8bdb0f2c1e18b9e89cb0d24123878881cf039c272857d900213b6319882689cb039c11b88010cbe18ac408882b0a4615ac72a85bf0f8e1f8c40c877107da02dc3464237900218c441440e7846e197c12980e7087b1e3c186c6330c622882129c78d0c5618c451240e78a5215ac11b80e7030508de12984e5046e10f43c7423789ca094c29d878d1caa16fc11b8301061a16942f6853d0a86096410544e584a618cc3188791144210f62be833e84a7094c21e878688c31184292443d84a61c5405d878c84a718cc31586310f2228244f48a2314421394276866913260cf44fd8a0912ca094c43b8147011210f433a85930dff1b6c37f860a8f2318c43158791017628923c8c6310a52148c2b58e550b7e060c06f89850ec61d9c4fe88c907da1a323c7c9b70c5a26e23c6c9bb0c4626e23c5c9bb0c4e26da3c4cab50e691e1e4db84a913511e1622089a28eeb1e143ba889e8f0b02c405988888f07131c530477d801217d2248c4570922016c70a477b888a21823bcc5051b551dde28783ed087210c23bac0af122d1dce24881290755098e14b813e83b3110413189c48127076404980108ee3206421c88108edf18040eb88d482030cec0088091020205823b6cb951a0606c4691476b84d637c231bc57f1b9d039e334833b013218dc2bf80e68c6f148c3b4830d0afe18da3b4c58d1b791d9e31889ea8ecb131c63f41d983b200423b1c441088a27623b0c92f095224ea3aec441088a27720b9c36702e51be622b85a507321fb20ecc1d90df11a9609586a4812b04a43ae4091812202523afc441088a276a3aec11f00211d6e414862d104d1d66464862d118d1d5e46587558c4623222dac82b0c4620a21acc3590b691d4e12284868e5b1d2441184210cbe180c0e9872d05e60b9c170886f1312279445f895d13ee1d461a78743864a1eca396c8230c06108432f87490e861cb23a4c17703a51d1e437860382fa074a217ca110c4e285217bc0b10aed074e21088230e9226bc0e988bf06921d1c33e867b0cba1ae41ba8a110c0621bc18f865f085e23fc1b8880705aa280c30f895c817b0b5440380bd0cba0bdc3e141d382f2074a3a4c9af0842074c27e882313ca27dc21d817f10de02240a384f50cea196c36d840d0ade1bac19e842f01ba02c43a4460382fe074a29dc33d0081025604a801083a7180c0e9874e8327064c29d41d38842208c3a88df3135e18cc43789f714221d4c21788ff1cc21cec32e80b10d7622fc7378989059e074a3a9c633017628423a8c421135e18cc39b8a108e9f26bc3158a148e5b24d443789e5090e22fa261c9af0c662842210c421142510be39688fe884310840c0842f1046093c4d74421904610bc210824b11fd108650784c30e9e0bcc17684208e9f208c2178743848a24d2261c4c3141d1cb612689ae8ca30c940ac4487888a233a217ca13090e060421746118be20a042fa44d58efe37e2217c48709aa1844217872d135d))))) (q (q (q (ReplayFast.packedGroup 6 0x8fe0b88255007208fc0038409000e12640be848f05fe188c44388390f96230c45c423f800e08fc204c7c510fe05f441788c3115108fe4a9875882e3095401c8171047e26bc3188a13091e1f4c34589e50ade21bc4ad80bb11fd08fe11f840914ea094c3b386f70b0a12cc318831513f912ce18a89a288130bac2928409098508fe3c5848f0dee161426184ed0c62001c11f89fd09662422276c78b091e130c37b8585000e08f44d184b311c9130e4518631119110262d187bc84af02dc40c417184aa00e426185290306001c3c481d1047a095c29185130286129c33484090b9e13b418e80cb015e13940b880c114f9173e29481f10c3e1e1a12ac90f0eba00e43b082550e5a0cbc003884b0b9e24ba396c88f0fc21f8c4c284eb127e234439687d88fc305f442242558ec21d7401c817d04aa210444788450fc60b7c0cc884b122a14341a7803d022619f40b484a10cba03c47498925125e1f84490484b89360662420c75d04aa02ec49e42558eba1d841af825509b11d863b0863112351d8601c852903061d7434587c912391d7613a861f0ec100e63ae803902ee246a3aec75d02ee00e44a4481d92d2188c4b3475d94fe1d7240dc81b03a516262c489a28f17094c282830c8ebb00e43ae81770f151d760bb803913761d7400381d304a6187c40dc49b13511f862d48a488ebb206c11e82530eba1f4c3f08800903705dc0ba8852901f141442880ea900b197c247842a8fe309043fa47e183a204b62b7812c8ebf0cd42e7430d90a2094a121c50d0a1e27da059c2cf132d00e605982430071091e220892a8167090c123830d0c5618cc4b687f101be02944ab884b0b0a143c059831f118611d446c865f129d101e2208954861b091c12186330c6225aa123c24309da0c3412182470332187c319849b1411099e2208866848f091c186833904860db429481750c662414050875f04ae113c094826717c10c361868243880e02ec12144078fc21f8c3f082430fde05d43e083390fae24143e9840710211f8612187e1121e0db440281d30c3e126c49748058ad618ac49f47e1848629d43f0824314ea235c46189548feb0744096424384861f26318893c84870db412182368b9f0bac2d488710b9e17c2121c17506da14a43158631144a1f2443c8cdb132a0c7c2d989fd0166090a3f3c63112cd1f860ba88488f931f240e6446f89fe11ba3eac349020d0d960dc8bfe84d3044c5e3884c823b0d942e082e5023a09a23dac25f033a00f40898bc686071ed45b68ced037232d2162c30305891f2673781f08f6b1ed40d681c516f91ed668c81ab177917b63e485ed0f691f261df83c707922e82330cbb507762eaa266c4cd1bb5145628a866085b70b6c13286be8f8715ec19f47799c7638122cdc57b0ef1041e18f859a81fb03f408380108423170417282108ee3115c3b846098536170417284c50b3e048c30442b9857227020cbc19700211eee19c8de48cc305046ac845508b507be1258b2703dd161e1278afa88e313e4238447d88fa1982121c5870d720d1c1218afa8b3716bc169859a8f7316e420747b7811a3a944e047b59ac60f145da47af855a203a3d6c14906761dba2dfc5bf0ca91d9e3b3899e887310e443d47ab930a1f8a3d2c8770c5a21e23d1c87b0c4621e23d0c81b091a1fd2284c2f10d89076e0ed85088f3f256443a8964825304a44cf479d9022397c47947998c4e27a23cbc6f910011e4e0e6856b03e11e3e429863310ed1e364d1863313f51e264728633120d1dc62808e69067d1db60c7822c8ed3092c0f7443d887a232a3b1c90b0ebb18ac47247559b8a242a215c90b0c4e241a18bc42b062d081e32382068e5b387c72f46f98c5620aa103c0b1040d190610088f68a130d843f040ff8a1203fa292c8a30c56232a291c8c70c66228a265c9710c66264a253c5290f1621743198a22887b189c46344398c4e21da215c6270c46288220fc93f0c4624f21d3c6410d9d0e5647d82cd11b90e1e31689e8870324243168906862f129c51143158a26132a17fc837116e221446187c884cf022c04488408433142447440ef90ce21142c4887a812703bc049420b8bee24e20dec1bd0629081e21c83a683eb1d8c3b841f1887a10aa0e6c2531bb90666003872c825b0ca40f841298c6627a207fc339040d039e04083830a4900e6319893a800f039c198800704a20d6c1bc817705da00e41c340938fce1f2c05b881c80d7024c3f3400781ce05dc003806b01ce148c1af876881d720ac3138826813f07d40cc8dfe8127207438187ca80d701ac32f85b480d71f1c3f1882b10320e04408405d8a9e151c105400781ce001c03583870f2e00e601c80591bf2107a01cc2f302660cc412883590c7e0d6c0eb8497013e374c1358e87062d001e17f800700be086432f806b0072039a003c219000e197c03580e704ea09140bb8759015e193c2a18314807305dc13a87590d9a091446040078432197c035823b04ea1b34003805f0f2e23043ac400780d6086432f80e7039a1e5c060875906ee05f432f82750e6a19f432e83530a261b3411d80af0aee02043fc8007027e0174075803901fe042404940eb84ce041c04940398cbe03aa003c129023e04b40498e3f000e0e540348039032e16c43d287a28d9b110434ec9fd0c5a27ea346c27708ce25020ecc9950c5a) (q (ReplayFast.packedGroup 6 0x3743fd871104be0d3c01e807b02d219f439981cf05da0784303859304ee14d42f840dd842201a2056c8750157126c410407b828613fa034c0ad0a5201a40f880df00f6074c09280a70afa1e3c0cc8325014a1614293814b0c021e2473080870cde19d4370865b0f1a110428784750866037409483eb049a0cac3c3407b81561434034852903e202b406f878f064a15f4052858506d6336c293860104da1e34070865f067a075c094807b014e11d2070c0690afa1e34220852903e202b406f878f09d602942c28cdb0b661e2425189b7049a1b0c00b80a708ee132a055c0690a5207c40558e190a021cb2055c0690a5207c405680df0f1e02942c2857d047a1e24730866f0d3e128c49d89b7015607441a384cb0f02088a056c52900d207c406f80691ba902ae1a6825f064a0504730808703a2090433786750e721a7c34d84c10bf617f4259821f03d6029c05580ad030e068c151819302220392034c17702fa03840cc80690cbe09ac19981e7040e0bcc3b782c70266097410c84a3118d086610c84a3132621dc4f4875113f508660a18529089e07d4286837310da1e8440987fd07da0d5401e81130cfa2a9c23e420783ce03840cc80690cbe081c3e38835113a097c16584a3112222b41a6819d116219bc3558461090a0aaa103c1e701c201a432f8199040e08644c9847b12750866136848d122a25f43a987a6840f0dcc352847b0ff9079e07081e705c20bca0f3c1e70f8e01a407081dd0cbe081c46341e783ce0384034865f043224ec43b875313d108660f3806901c2077432f82078a5207d422780c1130a30cc2ef82e1183d079e0708291033103860708db700d21c0407081e7040e241c4c9887713f6234c48c85930cfa1a9c3914207909e123410c886f10ce23a472089190a0a1614340820710c1079e07081e702fa21da0f3c66901c2128c3a340e180d20d64070889d118e079c16643598e0201a4070839513f6241c1ac8992872b054429488e90a0214141ca80a103ea113c04385dd03ba2fda254c9f7131223fc1acc74b1231038627581510e0201a4199852912a602840fa844f0952023c32886750cb60b841ac8be7047607dc74080e0895319a40f3872d0952280a166c2cd11751c0638080688e07208416687fa8e030ccc1c3c52903ee23a428281f5089e00040c787d686e712343fd42918946209a13ac703103101a61b98759033209d417982e102fa07643d28069007909d63ad8759033209d439a870100d319f432e875b09d622c42d784a1094601a4148875d070e27ba1b9c3730e0305f43d2437387021d643ad86cd1cc219cc35486750d36021c275824b0d8602c44fd85d705ad0636192818d0a9e1efc1b946a58fba12343f244bd8b5e23ba17cc24d0d85005e00b88a10a1a0b2417c8017097a1ae2325c4830869139e18d82d30e0112f6241864a88c30b2c25e40b782861c0c34086850c8e02da17cc31b15a9056619484e7011a056433a86db0cf205042304249849225840c782f90d49118623087e886e70dcc32447cb90f618ac4294633929218cc4b247c58fce25223dbc9710c62265215cc479130e0bfc47d82b913c11ed64d4863114151ebe250899a8c4f264c31389968c5b259431689668f4f2114424884f08f620d2105c88f122a0954160892e816f143405b820a88f70b2c23d44bf91ca18c448441cd8a52073425f89948f3b214c31888788eef17dc41e447b86a61ed210bc03d0226050c18d87b10592097c10b437d86fa336a105c20b08f61dda3ccc4a712911e2e169896888df0d3c1a4897284d3097c165826885170a2c23740fd85ba03f2134c34f04d1129e3c584a6861b0c34253416d864a05b23b0c34912c10b6e19782da8d4b0ca43db4511805e1442266c4a71d690c1e1a486a484d70c1c266412d84da04b2076c0ed04d5027e017809e842f0d3410b40bd863e02f23aec3910c9219440788081149215141f746198162186216bc2d7031e092c42347238646063c391472d8936128c504472385961c8a26dc30109b51a961ab8353123d13fe12f88f900790a2e0a7828a871b043c0a6838c811f218c04743ef9b9e36e2145c4ff09c20fbc237421d843a0a2c6dc46239922120c69946039946120c6b645ef932a21d44b845cf8a7a17ba2cec68b0305148e3be85f0885f1d2c63b431591be126c47042ff9176126c45f42ad8b861a9207ec265133203f40edc14f03b50a464e8862d13a50a263d782ad05220a220e7c65d10da1f043e888170fb505c64ca8623132d04b60cc8255007204b445f817111fe22cc411417184aa05c4096842113ca180c173832f091e183c217856f0b3a21bc11d88230fea23fa096c171025a09542918007039e0bfc2da88b30ea9073e18a83f302fa139c2e781cf0fa615bc39687530fad1cb64598a2b10310c560be82e71c8216742c2823b000e0c542e784871031173e3e088b3107d148e0b88255007205f43e38007110620d411fc8c3116904b611f8171025a0952276c7a713d910263cc89ec839f03ac21580af039e0904361412d825a001c0be84090cde19ec39a881088132184275879c825b001c289817d081204b42da80cb0eaa19f432e8e610f4504b61978805101e123c30781d1048204b421c44b384823812204c95305ff126400383530a261d6c1c08e41019602bc0e8824110d1) (ReplayFast.packedGroup 6 0x32a035c01700c2020c292806b02ea1f2a035c06b002e01841918529099a094c0438e610cea19cc32e869b0d521aec070862b031e092c3b481eb0ade0bf410480cb01ee05b414182c70596164c4b885f10b86206a070c323137609340c7816509cd020e00b806104a6037c04140cb80c2005c4d4862b1419020e0b1852900c2060a035c061002e1e5a030c17d002e032c030843905da0bcc41f806101060ccc0fb806b0a52063c070877b04590186041833301960d6c03580e505da21d40bb858105e608ec07080e711060184337867b002e190448540e780d6039417682f3010621d407080610ce61aa433a869b064a021c07380f7031e1da40f5856f05fa1a3c43940e780d603940418875066603840fb852913c211143b640e581060ccc035801701ca1024458866f0cf6039c215819905e60b840bb8627007a10f2073c8b10ce61aa433a869b01120c94125818f0ed207ac2b782fd1c9221cc280859305ae0a0c07b8a0881cb005c307865f0ade10ac04381ef1cc1032e0358083002e032c21c887502ee21ac0728845106a2184459849b033220fa072c083002e032c1ba8438819701ac04180e510ea05dc07080e7019603ac425888281d716bc337867b0e6a212c46840cb802e25dc49789e1116219bc33d80cb1175039e073823f111d039e730866f0cf61cd407387ab0fb1039e00b893e81cb01ac0418333002e11fc0728409116219bc33d873502ee10f2072c0170c1e197c2b787f1085501ae0be8083002e03ac176833300d60bcc1c3406b802e020c07587c110ea2084035884b0fad01ae00b808301d605dc43a88210b5e19bc33d82b101c201ac40885f902b22062070c953010705f400b87a302ee020a048c17112320552041c0170b6a0c5c176808305e61d543ab812502a9020e00b87570a2613ac2da841f019619f432e88b10c92398432885af09da03c43aa808108a606642508311072215fc1f74069816214e448c40619162398425e4017802e018403485290106395405d873706ea074c05081f5089e02dc6ea8cdb014a00242cf80e117ee02441128be103662f6a070cdcb10c2021c47940a7814e024205bc8190fae1f044088a2b0ade126c10488208107005c030808281230a8c042c1330be9020e53f807b81be375200bc08319b601a4004807b000e0df40308e6f02ea1e7427581990a521edc12f80170c62126c4d485a503260b1c09e818d010a12841f3899a810b113c228857f1499005e03480831cde01843db8cdb014a01ec2c285b3033208dc4dc89fd0882093c00b408381060184261807b0332143411b8069010a18c41a489fd151a110405886810c8e02dc04881cd081e16cc4328585090210d2042c08300c2130c03d8199000e01a413689a301c21e7419d87ad01220734076803d0cfa1ad440d88db010a1d34073876681230cec0eb8dd705361704172811d024e131426880910202083c115807e81c301844dc832709d2268c03484c300f606642868237093626a410881cd069e00f408987b30cfa1ebc0b487670cba0e4407886511c7a020431b40858a061bf2041c06100f6021404140b780c23752042c199098618c448d80070a52268c40d80b70ece236c0c1408380c2130c11b89b9127a0c6c16984e480f70184294807b0f261d24052858500d2336c2d98e6f097e08dc3db808309d218c4125808481bb0d7440d408582ea08dc3c285290f2612fc3ce86c3014e206c15181330325020e4dc89fd049a110400b407b80c2130c25f823700d2020c06e81cd00f639540e9803d0cfa1ad43a289b913461ebc53c8767103604142d28a4880f7018425f823700d208f407084210dee161403d808481c30d3c12f814300c200f43d8867d13721ddc48d40dd80c201a433481d3042202b624d87b48107018426184bf046e01a43ce8e610cde19ec39a8083039a00f42108e55010b1f2448d408380c208dc034866901ba074a030c17702fa018203dc735015e0d4c3bc406180f601a424c80ad066206641bd823b04a2018443a865f010609b43d3820b05fe121c24d89e081070b8c14d85c1098a048c7244061815a01a4198837b04a2066413680e50f4e01a412882ed00f60184447889d0596067406089851815018603482ed04a20cc403d835f06da18040cc80c1130a020c24d8061130e11ec49740838882091c23d898280c308ec28680e100c22454165826914ce06ac0dc8c030a863082030c08301120214040845f064a13ac0a0823b0a1a09b40f6873506a6018433e84a10cba192407881a30bee062407a86cf08f60e244be89790722292410e83ef150207e20d1c47b0bdd039630d806881c3225430b893c815b14a403480ad066621d403d84990c120dd40fa844f03ee000417f80e1031e20fa070c4a909360ae2056c06905da1264210807b015a0374070849b032622ea070c1a301ca059c07041a385da064e2d2835d0be1059e52a866f0cf600f44c18125888202c42ca40dd815a084407280dd0223126c45d40e5893623ea06ecdd70b0a0374070c49b10d50376286849b14aa27cc3378441016219ec370864b02cd02b648488c910f23984337849b0cf6282c01e8211132901ee034807b06621f1c24c882306f609443f1847b0c361fea03dc17d00d2126441180ad0f8221b43eb83230f8e01a424c88230a1a20a42fb849b1042))) (q (ReplayFast.packedGroup 6 0x19740a3894d09f60564298895501621a043238969063e250c4a588f10976397c0aa88d682b31fbc094894901fe2124088851f02b619f432e8147129a272407f88490cfa19740a3894d0cfe191434086470222147c2248955129602c40ac85850caa17642d98945022623d20adc7ef025203b44a441598d02191c30c895482ab14ec096c62512cd04a60c08110800f001c2ad4127800e1992092c007095d048e00384b08243001c25a411d800e12b208dc007096d0446003895e821b001c480410b800e279a082c0071011040e19488428203001c0bc895e81ff001c0bf895e81db38a44aa40eb81d603b40d68c990906351a07ec1c3036e32d207acd1919da06a46aa40ed9a02120c64240eb96ce3322028c051158d02e64e9815b133502de43c862f10ed02be05c80b7015d039e1d5849281cb0da466940e1827a17d2056c0ad136d037e20d8cbc81a72e0469180d317bd03766928d1f0786001c6928d1f18b21adc2328dae81b30a7c11940b9944226dc3128a22816f18bc31089ba815f289431489b8815b093448340ab800e0482053c6251195029627785990bee029435986930dd21cc423483fd0d310296277859907ee0fd43588698812305fc041c07b00ff001c06c407b800e209203ac775183501ae2c4891a80c31fdc058897e80730cd416e81db01fa099455f8999032d005e1268882800f14a400b8061000e094c26680390d1607544a44039802e01840038529099a094c01c862b0df207543e584a70fa613ac18f89ed0ade1b1404486750db610344ff4039802e020c03080070a4a00e41b382530bfe14a42668949061a168c3e984c509920bac03581d704c201d40b980b9045e046c102807e80d701840038853002e1e644cf82530a5213344a487d30ade1d8c51589a2800f001c06f8007010601840ba84c2800f01ec0488a75012201ec0038083002e01ac4248897063e336c052856b06ea16141218955129a11d4004859f014d024603d808300c2005c3e284c319b6169c175877c80f7001c03080170a5215f40f886330f1e0ce448284eb063e1e3409486c50b5a022437f8674800f001c041806102ea228a003c061000e024405580ad0c3e01ec72a80bb062901ee0558061002e00e403d409180c2214c0558007015a1f4c2b785a30122018400b87f104aa0bac72a80dd0b9d02b60308017129102ae003808300c2005c29487c511461e4c057409180c22002003c061002e14a40f886330f1e0ce430f8905025216b4305856f012228ac003409180c2268a041c061002e14a40b1808304a61334048859d03a9024600b808300c2252429484cd04a61a2c32640838a5602440b180610a5202ac2ce8083016e02ac048806101c21e740728e55021602b40e940e580c2005c12a812d119a126c040810d0f69038607080610ece020c1a48631016e0c7c065c7b313f9020e05b80ab0122018404180cb00c2005c12a812d093626a408680810f2102de070809100c208dc035868b0b4602ec17587bd016e074a070c09100c202ac247823701c218c41a48083066e3a3c2838103097e05841268081052627f2070c0ab00c202442478237002e039419b8e8f0a0e040c25f816101020382072c0ab00c20244247879d01ca12fc0cc8061093612844d486c11335039605580610122123c11b8017010e0386471825501973954057c10b103502ae0b18061002e01ec3e240918156020a003c091000e0c22055c52900c207c400b80ff0c65024603087888107217c030c06101060b9c29481dd0b3607d42278e8d0a921e6a030c061012205dc3ab4091810602440308317000e1d7c05781988123020c03085b5062e1d54055810b02fa114c3d188070cde19ec0658421055a0242065c08300c20c5c08580af8936114a055c08300c216d400b812d04aa10bc0be87a280c301840bb875909321084041817702160442030c0170156020c065837f04aa03841af84d904760b7c003842101ca1cd433f86ad0d021a84057849b00c2261a072c2e908da16a42a085f481c3005c055808301960dfc12a800706be136411d82df08421fec388803d0d0219fc35086ad04ae0682065c0ab000e1084289816306be020c19780170eb60b9c31f837904aa08ec39a80af0d0219fc35086ad00c2076416d826501821b340f6805f061e144410140ab86be020c065849909b2108411d817d0156042c16f80e108822054133816713f9038624d89f311f616dc43540ab8196020c24c810b01561082065c35f01060cbc3ad838105ce05f41bc87a504761b3439d80b10d39020e041801702ee225a041c0e10332126c06580830ba2005c3cf40e180d605f407280e10cde19ec00b896904022552072c0cb0106174400b84990f3e126c4ae40e1802e212473088d68107020c0cc801709462592041c17d010601ac00b8849010e101c065852903ba0384050844f17ee17744b240e192a6032e00b881d0c5a032c19880e104a20dea070c017103a18b40358255048a144c1a980af0932108439a86810d4219fc356806101c2101c3fc8dd70b0a08840d581b502c603042e082ed0be2153460140e1802e2512065c08300d6005c40e862d093210840be88491cc219bc33d803d0936256410889448107005c46b406b802e1fba030c1130341005e030801700d61d8c003874f04a614a4266853b0936) (q (ReplayFast.packedGroup 6 0x8fe2848a8c846f20b441b8599106104ee27c813a845b33740f38cd4844b34bc0f38d34844707bc69541a383460102110c3b10ac904961d8812482430ec4090421f87620a8210ec3b1071108661d8838a823b0ec408e411b8762046a10bc3b1074908461d883a2802b0f1400a420b87860052033c0670029081e2218014840b10fc00a4203895600520fcc3c9002907de252801483eb127400a41f1877a00520f7c3bb002907b61dc801483d70ed400a41e7876600520f0c3cb002907761e3801483b71c541d4409f83f6027a05ec24d017907661df8014823f115c2488e15023e0a2a0eac0cf008107460c08082839f120c2408c94839b323c2428d36838b13e404141658342020a069c0d302ca1af20d1c24f048a246a0cac5ed07d200520c7c3a10029059606b80d117cd054e1f38165002904b602d83ae820b0a2400a40ab8156010201cc2610071005600a8105133503ce04480f2820b06040824015820a05fc42c801513a604143dd894b025a0dd44e88153008206541a482d5101a063c35c40158082005421b819502a6093404386170162271200ac19502a6005402081d110b22954337818f8cf638a44e24015820a00541fc89d2825b04140ca834902a60c74096804100f6274c38f818e825b04b4279807a825b06540a9804100f6022c2b9812d1389005600a89d4832b04140bc88a682a7073c453801513aa23ac02081051c3a274c4e283210c5e38a44e8867b0e121ae40ac8978817304e42394015802a0db430980b8802b005418e810506da068c475865f0329005608281cd038a073c0e88859020a13f41a5865f11d6202c6cb88a7010e146c4e28e29016219f42bb865d086e054c40381a101e200544e341d182fe04120e7c179020907360ca81c58c5227420d1c9d10c52266a0cac179114e065402041a1898e1c5a0cec51d110106665bf848516a9065e3838032832b01ec048819501da0c6c1a4818f90b21ecc4e2418d8f6601020c4c5e90929041603f810482530bac09441839a42120c645417d9246240c0d8891282cf17fc0b340ff88ca03fa0bbc63b073a00ac09f417593fa05ce31289fe82e305c45a58c110356301a0b8c171168206b459f4171838a0d920b6c16d1a2606ac66e416d838a06e4656416980021f3413e8b7682cb05941e483c707722eb20b3c601015d059633083cb077a35aa035c06b1375058e68481ad01e905861808a9482ab09ec07640a7814e2322085c8c7011b18bc464407b82c601ec076899f011a042c0b3897c8217267c1678160811b27a4085807b01da267c31787bb13d501ee136807b02aa042a03dc0ed021601ec046816513d20b54020831b06920dc435c867b151a2762046c16513d2042c020824d11e63874046416582c20b240b2897c82cf042c38489ed032a18944f5416582161c244f6816501da06540b189eb0c4a267a0b2c10b05a605520b0c10b02fe21840b18161133d058e0c0810a82c3042c18f817911560d240ad83710d7219ec08581791156010471489d882b7093c0204159868a161a046c62f13d501ee0bc88aa808301043e3817900f5010603d818110020104415808d0c52209a046c08d105202443e0880102b60564410853b06ea1f5c3b0881082b3023441480bb01221f04400815b05321f52046c04110561894400404180f60104411808d02b2209a046c041104620040ad80910f8218bc41486690ee21c0a020c07b1002056c04887c10082209c31782d5093e20a441084fd1c3a1f5c3e1881101420cfc2d589370a8e0234239813917d1010604887c100f6147c0ad87090ff6103c16085b31042187407283010fc6010410b85f71051056e0ad882700f60604400816301da16b40b041638c5e20a20b0c07b02c20604400416180f603b40b0882902b618bc413416189fa18320adc0ed028601ec0ca882902b62004190817f05d61f0427b862510561c243fd81610cfa19743e881631046145c291873300f6065441485930b52181c41084550e4a0fec408863d093a202a0b1c07b032a20a40ad880105d6189441585a70f7905860ad8801007a208c31788271caa09d43f1415b830201ea0aac181133d04b62058e28821b04340968179110504b609688e5012220fc47f87d702aa056c46e4155863e145c086803d022619f4340867f0cba191c32286c511e613ec0aa890b0df618f421b88eb11ee0e8405884350b8a23d20aac10d0f7218940aa80ec82b71f5c4728349021a1c24485815b121204340ca80ed09ce1aec32e8375116223ca0adc62511c905560ca8908825b060408641298b4e148a088cd411a1a06bc69741018bc6049a00fc467003e1a1c09140ff87861adc6d1812481db03b4080889681db03b44ae812d12ce03fc3b8895881ff0444076895d0a3a04b44b384fd01fe212409489490a6210dc27887ef12aa387405882f911ad04b60968965025218bc4a4412d822203b44ae812d12ce05544b481599caa16342df412d81da25743f78129129203fc424815b0cfa19740a3812d129905560948625129104b608887130cbe256440388d681db1fbc094894901da05644b487ef0252252407f88490cfa19740a3894d02aa235c32f812c82ab04a44a4834902b225a431489650fde03fc424867d0cba25540588517010e0934403857712b210dc08887ef0252252407f88490cfa) (ReplayFast.packedGroup 6 0x2fc1c8809707c6065402c801108b2094a05fc189023a03e40bf84d48087047403f8043031201dc06b803b01f202fc41d8b9302de034c5ac40bf833e03e40c48077017e00ec21b818900b2159c0a940d3890608440e94043819e10dc03f817f01b6034c08e83b7008604dc5fd846508ce30742a58c2481a701fc0bf80f90476062426a80d281b701fc0bf80f901b6062426a811c833f067c12782d112e1036e01d807f02fe03e406d807f02fe0edc06781af036204dc5fc41b1819e010c0d7846508ce30342a58c128343093c451419f849e26da0c4c23b0312193c2a181bc82af37dc050411d82ae03e403f811d02fe00ec11d824f013a068c4d188a312e2246433e81a110a6067c4dc41a183ae084a0cfc7330cba068c04e807f047613dc1968e9501e21d0402185af01da31f42b784670c0d055e07c807f023a05fc01d80db818e093c4d188a310a601ec06d843b011206c45ed40c78476112404e81a3049e268c451885312e201ec1a789190f6619f418c86b51b3201762b780f28077047404e823b007601740ab80c7053e086c0a9405d82ae01720afc01503c22fca068cbbf04162ea2034cba504162eea02ec0f900fe04740bf803b00d20174068809d0476086a087c24f137503460c281a300d208ec0af8dd30ac602740d181d7008608ec0cf80d1002a11942318b51177a043c2a68d8881a32e840688bf2833f078410581b316e5057e0af8b4704162d2a0abc0f9023a00ec11d8d8d013a068c0eb822f0602083a034c54f04760274226841904190176226807f007604740bf80f9013a197c12789a31146214c4b889b9123213dc196867d0cba1ccc0ab80f107de19c4239403b80fe05fc07c805d09aa017407c85630102047407c803b086e093c03389a3114601a44b8403b80ba01fc08e817f1c0603e410e8df900b2030402b823b02a606841e081d30496136c140819f0a9200ec223424b80fe13ec298851f0b1508760128dfa80bb01fc08e817f00ba00dc11d81a78346075c119822f06d2162a0ccc199184e082c616419983ce07bc614405d80ba04740c4c0f9030b093c0bcc9a30162228a02ec07f023a05e411d809d034601740afc01503c2057c614417980fe047411d809d034601745a3820b1696057e140823301ca162a02ec1d700ba0c04117412f825e2fd40f38bf2825f07bc1058bee82472fc41058bf6823b060403f40f982f2020a04ec24f04962392039cbb303ce2ea2021c24f135100ee03381a70331001608e83a908f204740978bc30a7a010c00381850756361c01d821d0a8209745c18a3b146e2e2c5a18b57004600145a6846501c6048c37786ed0dca198c31c8063071e03ec07c807100e638bc08a840304e209e4328834f0ced001612e85411706008c5b78d8716ae2e2c51e8a39030a14fc5c68463013a057c0028b8e82bf118c154855d0b220f4c39086e50e361c142b8838e813b2e2c5c1821b166e10140f488ef11fa1e546e78188800b0eac002800b04c2122420e815f0139098620a83f0843b0474097821d000e09762a08015035633d210ecd87043a150412e8a3d14720eac00583f1091213e4225425d88ae094e29f87ec843b16ec04141b5855e020a097c541025e07e40ec8b82825f2e1c00a8d2c823b04740f881e70a822e0a08ecb85002a15046954043827a14fc2a08043002a175c69840438bae2e32003c11d16c2087408e8b61000e06d465f8043025d09463368120825f04745b0812f043b078465f801504e904be08e8b61025e32ec10e83cf19720954133421d823a35c2108c51d0e31001e0038cba836b047417a412f823a001c5b0411d84ee04741e88cbb07ba32fc2aa81b5025e32dc2f181210dda1b4410e412f84c209dc08e83d119760f740da804d04b9047613b811d025e0f5c1a0412f9976094c0974145809e085a097c277025e32ec65c81b5000204c463c81450daa1bc4108421d836a09dc10b804f194d0846128812588ca049208eccb9036a09dc08e8bcf043a32ec13d821104fa1b52108c1b5025e000413b8145042231e4216816f180109ee65c821d1976094e2af8ca6843b09dc1eb8cbf026e04f46228101196d047665c8277036a0074097800107fe04742328250823b04746d1821c836b04bc23c8277036a32ec1eb83d1155504be13b83df07aa0f6c65f8cbb197204f465b8101188a09ec13b83df197e04f465b85e307b632e41ea8cbb0aaa0404622812f18f20484026825284fb1bc4090427b890604bc63c4277856632ec0f78cbf03ce09d62a08cb884db1474195404387ae2d840218139196e176c133c53f1985094609b8c44836b120c1284043800e32ec1e78cb9188a119429f8cc311ce1b2c37885d70235001e0f88007090606d463c40078086097400381b5994e06d41364007800e32e41ec8083073e060413381d284db04cc65b42698106099e0d083c084c304cc63c425f8bc6095a12eccbf0682095e2aa812104a71cbc10b400784a6001c6624253873e017c1c183e504a617442f28cc304ab118c4738da30235094e1cf805f07060f9429f8cc308c6239c36586f1023604942ed8479090632dc2e682b718f1001e2ea800684a304c463c424788760102122c205008100e61b08038829b053c0a68032848721ec31288788483131c15983c081b70224058843b01b6195c32c867b0cba)))) (q (q (ReplayFast.packedGroup 6 0x11e4024811101fe05140928479029e31b462085e1009a048437686d1042e157c62a414f88f2178c09086ed0da206dc6288555042e013461d414581fe01240888131026e11e40a28c6b187e31a42f0804d04ad051607f8049022204c423c81451aba32742f080e3009a09441528d0c828b03fc0248111027a11e42f181210dda1b4414a813108f2155410b804f009a321a07fc049022204c409e813708f2053c2ee81210dda1b440a280ff052a325c2aa804d042d05166268c610aae05120a7cd4118ca04962328021024a1bbc372821e822f0d2405885190ae90446098804904f6131c10783df039d0126098849705020122030c06103ba053a030c06103da07646ae40618512358a024c131026e0a8c01b8279027a03e40e884791b1a0664030829503de01246868d41193a157c07182a50222045c12c866b042a069214ac2951ab901860f38465041632846a388bb00c20a9468942a38546079c1058c6c854731ac0f78c688543083c0e7429b9176254405887ea853307bc69f429783de0a5669f81b71a150a260f38d6a829f07bc1058d5a819706ec0a78d928077083c144807b0082074406589a3019600ec0e8856f0122214c11fc0f30db21b7c33d8679047d0a4603d80410876268a065c03b01960244020826700f602dc1a4831f0f6627ec31789fc80770104149829101f207442b78091052a229441c88af117200ec0a34295819603e40e8821b0217042c4514293841e0a22148c0f903a2083c1328613014d032e07c81d1041e099438a80a70522010438a820f04ca074404880cb10fa26fc1a4831f14021ecc14489f081970a44107826503a226e4107826500820a4414981cf03760d5c18f80cb00f50a4e148820f04ca024443c4291808207440488291052618944298357041e0cb40e789a303761ecc03d42938522010438a820f0122073c0dd829306420d2403d887b0f6627fa149c1d10e2a26ea148c715041e099407c81d1014d0a2e0e889b884f3115c13c42898376073a141c28303da076469542839a66079c69640838a7e00242f8407780ee020a0d7c1af0105062e0c5808284fb1a44041427b8782020a13cc72b010509b6136808284ef1ca4041427588e2020a138c719010506760ce808284df1c4c04142678576020a132c2fb01050396072808284c33874041425d8c7a020a129c6550105093e4bd808284971bec04142418e7a020a11eccd3010508d67288082844b1c2404141918322020a111c70b01050876494808284370fe404142139116020a09ac135010508467038082841f147404142078a3e020a102c521010505ee0bd808283f3112404141cf8a62020a0e5c52f0105071e2968082838313f404141bb89f6020a0d3c1e104162e0a028c0511bf1029e05388a2820b0f94082418181d6070c0d48c8882ff37241d6810482c7244c42b8a5280ff05fc03f8d2a800f060400381630fbd060632181c7037505fe03f80151709058e0d481c116dd01f60f08d3480ef01f403b8db48277081417b40fd834e010207ac16301fa03d206ac1e103ba2e1a04bc09d008100de06a84510cd2035401b826f0302113404b80ae81ab0744041851d01aa14c2095c1f903da07645ce40ab9a8e150469f4037810600dc055812b0a9a14fc2ac412b88ae04e409d40ab806e09bc09580ab05ba0b8429f817f0a9604120bfc5b109fa14fc2a6817f058a1514375417f853e13f433482b51bb60c1419e825b0b1608d411e8d70815700dc095813f02fe152c29f810507560a5c14a8558806f02ac095851d0566124c26b817f039615ec32f854b006e36a20e5c12b0a3a09042268530815704ac159869104de16c4055851d0a6209bc22681cb0af636b20e5c181039602ba0e6cdcb11da021c42d41b383ae0a7c117416382c63342074c46b01d106c60e781cc835f15a42c580090315069e103807a8047008c1c741a183422e7c0f88d5a834300540f38baa833f12241d4418b8caa03942c64189816e214a0c2c9fb0c5e268a0bec175134505de6408b5b035632220b7cd6103e22e920abc15703de07845d74157977207c46b7411d823a2e8c1058bb8823b00540f08d668227044c5d781e71745044e00a81f11abd036e2cb861c81af0c7c18e883e81ab19a406a808309fa02ba06ac5c302561d92055c0ab09f204ac29784fb05ba05dc06a819503160b7413283010d7d0356055812b0481031e38a82ee817f05f436986c8812f15ec39e407f83e2079c5c14057844a082c11140438602199a01dccf101e500ce30184850902327a008c0bf00fe05fc07c803b0022047431e84d48023031c05f804301f200ec11d8057023a374c04b8077006601641f385e9002212e202bc0bf0086015c04b40d384e631c204bc0f9012d015e2e5805700b20a9a063c0bf00fe05fc07c803b0892135406340bf8476069c04e4043817e010c0988188817f010c07c8057012f37e408e4043808601fc0bf80f9013a068c0d0818501ca043c12787d910a6268c33e86b5015e13f432f833d0dd6017403d4043808603e40d081a3023a01fc0bf803b0476112426a8157049e0d0c42989a300f61d0c3d980ed065a29d44dc404380fe068c07280f9030a02740ce81d3017603e40d0807f02fe093c4b889bb1372214c089884d0b7219f406a8ca2802301fc21b81890076010c08e8077013a) (q (ReplayFast.packedGroup 6 0x8cc0e881a2817f100405f829f0c9e0e642a780a31ae203540ea816881ab037c064858b041a064404b406387c6018a065c56100020354065819481ab046c06a8101079a047c0dc8cf4823f158400080d5023617440dc8255024a33f208dc001023e046c0238b868237000406a81010ba215841e68b83023608842ab8b6e82371c34378811b08c62e34092c54d1ae1035608f8001089a035208fc001023e153c17a41239bb2098c1d7411f8ac2069c0fc8194820300042b081050197153c6b84001827a032c08084370002048c2a781be8203032c09e8001026e049408f83d503a204c400d81d3030604c409b80cb027a0004092811f07aa074400d81d30e3a04ec0808d350906324a092c0cb03a20f6c1e881310036188c0e940cb8002074400d81d30586032c69a84830262324a065c01b058607bc09e8d21036e33da000c1d10256032c0a280010249051623c8ce1026206c42de8622819711e467083df019604c431140cb82620f741ef847919c204dc0d885670a7a17342e386c7040e011c3c180cb032d04ee69584831919000621b83dd000215a2095c01b03a5049621b8c490505048e0ca801b1555047e6968d391a46040462e41098a960902025c11f0212083c02541218486214a08ec1d1023a27f203ac0c10446074412c81a300ea010208fc20f04f20e6c025c04b023d02560ca809502a5045e2c285b304a6185407c8081808227fc4dd88cb048a045a007c21d0e2a10dc11d86110e4e0ddc09e81390cbe096402081d700ce04cc0408105053e03e42c580a704720d0c71b89f313fa003c4334081850206bc0dd86110e4e0ddc12c81d70e2a197c020823b092e07cc14f853d084e08e4040834306ce029c01f817c823b18944d140cf8382033c3754115826203aa061c16d0185044e650820b1935044609181dd03b22fca073c20f01cd03fe07f82d9059e1ff207fc80305a21fca067c3010479011e023824700f5011e21b802d03a20a4407c821b012201ec02088b510ce27fc1ab831f028e19bc32e867b0d761f6406783710c52011c53a82d301d900b603d81d1048e0a444fe802d130603fc112817281ff091c01ec18513f900b60208091048e219c0a3866f0cf627f4317804701f222d401e862508421c544ff400183a200b40dd824b000209144ff89a30c4a0dd44fe40e18b4209d2000c137027a153c2a5829d000100b637a85410b4a0382000c001005a03b2061c88d16c900b601680c281eb2d440f78b4e81c7025c04d40dd81ba078400a8b0481bb29441058a4481a7096c4b78258808b011407183a7071d02ae03380408047008c089854102ad008e0558383023a0ea46c380ab0706034c0e58023016b15a422680dd084d008e1d5802301221dfa011c0ab008202d41d480d30396019c6c38b5d00060fcc20a8569091210a42a18b7b055215745b580f517820f4c23187210dca008a07ac5eb103d034e0ec8015176d02d600a8a56815702d40558541016b02d46b380d31a1e150c0d58cd681bb00240f940d3816a2e8c2a08bb8816b078405a8ba2819306ec208819e816b1584055c54f12c501f605581f100f902ae5c281ef171102a628c818f1b822132028c05103ce05ba026c1c10dd500ae026802a8137069c69780151711025603681b5075101b62a086f5073a0c4c0a9406382560682028c16f002a2ec2027c1d103a5013602681e71a8101361cf81eb0531012e10780950916032a015c02b1a8d01264c28040808f010403d843b13f500b601680d28057082c69f401b80560124023801b080215042a78cad0386344a015c049008e006c098840104fa1504015813d026e03e423c804b00a237ec2a7854b053a07bc6088cb11a3209cc233829a809730ec62a804d04be07ba024c131003610040258047003610042a0813d1a0207bc68240478036150409e81370092013c02881ef0a9e152c6328ccd008e3552028c13100361004025404f8092157c02781310036150409b847900a2085c36a8e0d0de204842ed85e300c60a94717854b18e9018e2a0854b19490146024801b0262100413e8541027a04dc01b81ef0a9e152c02881a91901014614e82a5035203d43468c4a8093006c20085410092153c0db81a919b9012600d8401070604f402480aa80970f6c13440498a9e06b46644047853a055201fc519027500ee10784c9039d007653a80ec8037006c15980488037012409e8137012203e423c83d700da0f5401d801b003a04946318c6707fa00fc5fd804700f2012c0ea80dc809707f431a4047979a0324020403f80a2084403d401d803604f402483d71a8211e42ee81210dba1c3c110855719fd006e02483d5007601b41eb8131026e024407c81d108f2007401f801b193a038c68682a500961784128401b88f2178c09081c30dba1c3c376806307aa08840e481b70a6e154c6558c871a2233d407181e3181a011c02282cf022a026c0ae801b17b207f403c409b815202d43ff403f98d606dc627401d80920f5401d806d026e024423c812501fe178c09086ef0dca06dc62b801d13ae314a00ec4790bc6048436e870f036e1bbc01f801d18a60ff411085330af2077c5e580798136028403c827681ff04dc23c813107ae0f5401d812518de31cc1fe8c4108f23154152804b01fe178409040ff8dde1bb437280631c4e0862024c131026e) (ReplayFast.packedGroup 6 0x3c40704043840a00e410388cb0bf2029c53a80ed041e024441a88a3116a01040e9850b0112051c021867511761b6c02e82088087050422a845b057900e6028820f03a6081c01c8307040a0124537867d0cba015c0208091008603ba028c20f03a6081c01c8307040a012453786830e7e01442c780c109c612142408bfd025a30ba02bc20700720814035807480a30104103809110f6014410389ba80a308141038039060e142c049816b0cfa1974021c147006900e60208207008627fc0488207008626ec43d8349063e38a43d9867d0cf601ec32e86b9007200ac4858087100e00fc0288a0c8073081c048887b13760c7c269805706e2016c01c80b280b7081c3c589ba80af081c087404380860102028c1f91285010e048804300a2219c4d1862513fa29d4076805711620dd403d4057808601444d1862513fa29d4076835700a7197435d84e680a3081c0f240438122081c2628043015e014432f856d0ade01ec11f88770c52214a028c0b106ae02442858097000a011c03d8dcb0aed010e0588357151a1a0432d8043013a083c0868a770069010e1ab80bb040e024409080230f6600d6002807a806700442fa402d8086041200cc0070be900460e88019027a00b40e980f9032a001c04882e505d600cc0288035008203340538121002211540a18517000a01ec07680f705821f540528974806b06542a780470cbe016a019c033032900b60ca800704ce00bc01680338a9e05a200cc13d032a001c12e854f043600b40b44007803200cc003813d02a5001e0198019027a04142a7844d020a106c003403380660ea2015c02b008100ce00c801b000a113404a40198bd200641d48053000a113200cc5e90bd6006401a8133000a03f4226803280a7059410787730339008e18f802280a30e440234045840e1762021c489075d00ae485824d137500a64ff86291345008605b8854803304cc24b4013809e041409e802b03a2006400981f503ee0dbc01089b70b4a26a2010c1d10bea11cc4d54019826e0412009c105027a00ac09b80510546015c0e881d303ea004c0f38483193a04c40824013820a3574010822d04e6004c3448db101f6010a009c27300260062010cd5d004204142a480291a2635bc12d869500de061c0fe819900a604bc0388113080a0112028c2c704160a5a021c131022500ee46388a30c52232a01ac1d3026a1082017c1f90525008e19689b8800b0014011802f03f200d42a183e0805f008c002802f0d2a153c01d402f8046001401780350a86018201ac54f004500be011854f00460014021802f006a00ee2a18104806b074402f82330076096c32f854301f206640e88041014e02c408e8080805f00140218035004606bc0828029027a01bc015800d038e1ea400d8023005e07440dd80ff002200042a4825b044e08a40fe81fb0cbe109c05784df01b61daa01ac0050086008c0e8803703a600d40d78105027a04dc2a685f508e607dc0fa8a088087074412c81a3000201fa01ac36101a608ca011c035004607440328001034601440eb8069029a0f7407c80730466010c117858b06161dba039c0771afd01a60d7823304620d9c6c64065806a008c0328e7d027a020a032c1d104b615fc2a08212806b008c00280350a82018a028c1d1012d00d600280230a8207e414080ab00e6008c0fc80050a8202ac0d7805103a2045a011c005004600d40a9841b020900d609881d10036074c09e8005003f03ac01a801e804707440028007003604f40e98023026203ac01ac1c3036e1bcc6564023800e04f400d81d103a604540e88007027a006c0e98131003f007c0c081a90906344a00fccdd09063202007c1d102f1001e0a981f9020a106401181d1018607c40f78b69167a194c0f4807d04b628fc19a833d000e07440a981f9018607c40f78b690122156400780a3020a10440dd8421041e09b401b854b05de0c0c2e8801f01ea00d41c6400783de1564241813302ed0016002800680b7096c04b8d70800b00141e781f900b500ee12c836901a5003e0b186d7121a06ac56b4007800e015400d83ae800f00140fc8393032900160e8803b000a001c00783a90f521a5c1b1806500d2096c32f80af06d219a404f800d0755003e0038697000a00ec0dd8099032a0ea417580b5013607fc0fe8091084e04cc0f985e7001e03b204dc069013606cc1b08066816b0c4c0cd40998752001c34b802f000a00ec01b80dd00d20bbc142828d013202fc2e440078752006c0e8803b000a001c1d480a30ab201a405a819502ce06ec24484130aa200dc0b382ef0b920a1c14780bf86d21dbc35780e2816b00dc177809981ca166c057406984b2068c04d406780220102003c1db000a00ec159829f0ab205c42c580070e4e0ddc2bf80410aa2019c2f380d1022e01a2003c233018e026a002c03b03760ea46248d87053e14f42a180bf016a06bc2b48099000e06f406c8005018f068c0bd8048813314fc30887270132003c09480ec817f00ec02dc53d042500ee2a080bf01aa151c02d854f018e06ec212803b0751031e2008385082e028c1d4820f03760594270405b8a9e106c1c283ab00b60ea420080a30ab203243938377147e162c19a82c5018d035605f80d50a9e10042ac841b08321c9c0b08377128e034a06ac1bb05420ea205fc547017e10042a7829f1ae2))) (q (ReplayFast.packedGroup 6 0x1e0e88097000217841a48005011219ec35c80690122001c130883e800b00140488866800f000c0c4400583a2001402189a300021784004834911ee1a8c03d400580120544005800d089a001c3e7841508360004001844d0376059c01480050ad2012413580cf003600b2003c00b0012001c03288f6800f000c00780070009003e000801b001e00142ee8b3d0212057a007c0030ad10036005800902a2003400784230f9e01e40128062801f028404d80030ad20442006c02703760714036400b8012002c013844d0af60012005c1bb0382160a004c1d104c2001601e80038ba200060e880910002000c0578021001203e4085800500f6002c03e818d0b0a0114237400b812200040018021063e0cb44de4009800227ea001c00101f2000c4634007849e0122001c00113f6000c004865f007615bc003400980be00240008093002e145c0488047011e26dc1a48086801300040498003136e241c1a48065008600fa003c09f00f5000e0488877000303e400080050122074400788528003001c00089ff000602ec0018a7501da0d2c01a8007002e11e405488f70122219c1698832800f001403d8091000629d407680050002011c00b80f9000e02ec0e8847900560264054810d0bf2020441a85151175001e07c800314ea03b418d8001000a011c0e8801708f2082429d856f00560264054806b010220d2001c0050002074403d817d0006024409080750cde19ec044801280070744000800301220482001c00500f60744000817d00b60a2c3e8866f0cf626ec03b80128003001c2b380010f5204e4002803300021524017807b000e159c11a87a90a9e153400b847908e60034005800902960524018813d000608ac0bf82eb0efe004402d840510ce2c3c540805f046d004652e8a69024e29c2005c01708f2001c2b380010a9e072c5554009802e11e400385670002153c3d48601000a014c1f8800b00110036003856700021ea42a7801708f211740068009827a05fa000c091000e00042d280510325000601980070ace005400c813d0022000405180088003000400c813d006603942f3800503a2001c12d80bb00f603e42b38225002e04142a3830312c6181443c89b9003a232200cc015000e00cc09480e50ace005c23c85f50a960064550801e8033005c23c8038802b001c2b38019026604c42fa854b0209000601980e5000e159c11281d100ce00542fa81930a96169c00b8479000200e60918104802b00cc07285e702660052019c033000e159c01c8084806700e40e88259002b07441128067000e159c01980170002032c5c48d3b192600542418d2f079a34d201cc0070ace089400281d1002e11e403382590072024400080cb1926120c69a8119075e1dfc04540398032074412c822500ce001c2b380170002040469a84811a7a179c1b1402f8b3e090200cc01708f204b2004c1d1000a005c23c83af00160fc402a800d0232062c1be80070ace18046e880a500a6179c004845c802703e40534007802e11e41d48007010600642a58012802f00bc00b83750081005e00b8091012a0174017804114ea03b403d8867049223da00bc05d012a024406b802f008200e421b81d103a609bc53a871501da03e403d802b069602740308017031a20fa04ec34b0132020445d8107106900ae43d802b1196017c04e405d805e010453a81d101da01ec4d1805d11ca00ec2b7809110a60c94035405d805e07440e9804100ba025e048885280bb29d4076807b00ba074413789a90e2a26ec4d182bd0cde19ec03b80f91145025601780bb008300bc0e881d30e2a03e405380ad0376010c0138037086e02544d1897113760d4403380ab0081025601781d103a61c540ba802f03a2074c056871501f2029c044867b0d721c540e88043006e025c048812100460252056c07b005e07440e9871501f2029c04881210046003c1a4818d02e900be0e8802f015a024401040ad805e108405680f9021502b64db802313f602bc334899300e219ec35c8094805f07440e980f913f626dc46383490162197c0178093120e00fc03280ac816326dc4fd80890cfa197403d8075015b024443b4097932a18944cb40638756018a035c06b19e2025a054c0610219029600585f5027e03a405283f1070a014a052c2350ba626642f940419c6e010204fc23f008100e601c8264813b226c020409b839a010201fc03f008102666e58040812f03cc020409582b20102049c0ad0081005e00b804081170314020403180620102044ce290081021e2bb8040810309fc020407f817a010203ec6e3008101de100804080eb051c0204073857e0102038c919008101be546804080d71b140204069901a0102032c08700810186126804080bf02c4020405d8116010202dc0890081015e01c8dbc80a700e427040278072073a00ec04106920c7c0a387b30cde13744c1400f808201ec27a80891146011c4d1800f004e26ec1ab87b30e860074011402780820fb428c8715044a074c4b8884d01521a042b380268013039400485f500a30e5c05c4049809215a41d4810480930b0c009813d010615a2021c03904e1005612a8014807707042b6403983a208141038039007600e41028207014e29d402088cb114603b41a58053040a00e410380a7008601ec32f888314ea03b404888350082133c2d781031176) (q (ReplayFast.packedGroup 3 0x24441a4001800200140018007063e22d403d806b0ade00ec7468241110603b403f85ab1175000e0e88002800f0014000808d0cbe1f0c44188bb00fe002a001c003021600160008007000a00241a4831f011219ec35c85e102b60dc2005c59b01d9002600581d10086001c002807b013e00242b78585001a063418c804d004500361a1835700ae26ea005c1d10016013c0fb80008017000c0008167000a091402f8519006e25c403886810c8e002c22681bb001a26a422b804b0ad2039c13e839f00b210c41f580530bba2a0a006c2030001002e00081b5040626a2004c007000a017c28c807d00e60bc4373868500dd) (ReplayFast.packedGroup 0 0xf9000a074445180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23474 : (runProg 6 (evenMask 217) (s23474,get4 s23474 0) p23474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h83 h103 h108 h114 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u50 := (R u114 Z2522 114)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1135,(R Z5837 u103 103),Z1135,Z1135⟩,⟨Z1940,Z7083,Z1940,Z1940⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨Z1330,Z6130,Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z7314,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3464⟩,⟨⟨(R u76 Z496 76),(R (R Z5499 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1484 93),Z6538,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z7579 u83 83),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5682 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6818,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2780,Z4451⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,(R (R Z5869 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1972,Z7122,Z1972,Z1972⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z297 u72 72),Z5263,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,Z6246,Z1360,Z1360⟩,⟨(R u44 Z2247 44),Z7364,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3540⟩,⟨⟨(R u76 Z543 76),(R (R Z5547 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z6610,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z7634,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3852⟩,⟨⟨Z953,(R Z5727 u103 103),Z953,Z953⟩,⟨Z1770,Z6842,Z1770,Z1770⟩,Z2984,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5099,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1204,Z5987,Z1204,Z1204⟩,⟨Z2039,Z7182,Z2039,Z2039⟩,Z3327⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5303 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1410 u83 83),Z6378,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2307 45),Z7507,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3618⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5591,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1552,(R Z6735 u83 83),Z1552,Z1552⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7691,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3888⟩,⟨⟨(R u20 Z1003 20),Z5754,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z6875,Z1830,Z1830⟩,Z3032,(R (R (R Z4764 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5161 u56 56) u120 120),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u29 Z1266 29),(R Z6050 u83 83),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2138 44),Z7239,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3401⟩,⟨⟨(R Z379 u16 16),Z5458,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u76 Z1445 76),Z6450,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2328 109),Z7540,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3680⟩,⟨⟨Z722,Z5645,Z722,Z722⟩,⟨(R u93 Z1590 93),Z6794,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z7737,Z2628,Z2628⟩,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z1105,(R (R Z5798 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z6974,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u64 (R u44 Z3071 44) 64),(R (R Z4818 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4863 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R (R Z5847 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1946,(R Z7095 u83 83),Z1946,Z1946⟩,(R Z3205 u128 128)⟩,⟨⟨Z262,Z5224,Z262,Z262⟩,⟨Z1341,Z6172,Z1341,Z1341⟩,⟨Z2229,(R Z7326 u83 83),Z2229,Z2229⟩,Z3493⟩,⟨⟨(R u76 Z500 76),(R (R Z5504 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),Z6550,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),(R Z7585 u83 83),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z6823,Z1734,Z1734⟩,Z2807,Z4491⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1183,Z5956,Z1183,Z1183⟩,⟨Z1976,Z7131,Z1976,Z1976⟩,(R u64 Z3271 64)⟩,⟨⟨Z302,(R Z5277 u103 103),Z302,Z302⟩,⟨Z1380,Z6272,Z1380,Z1380⟩,⟨(R u44 Z2254 44),(R Z7490 u83 83),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3566⟩,⟨⟨(R u76 Z547 76),(R Z5561 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),Z6656,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z7640,Z2435,Z2435⟩,Z3857⟩,⟨⟨(R u20 Z991 20),(R (R Z5734 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R (R Z1812 u97 97) u103 103) u115 115),Z6846,(R (R (R Z1812 u97 97) u103 103) u115 115),(R (R (R Z1812 u97 97) u103 103) u115 115)⟩,Z2988,(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5123 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1212 20),Z5994,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2067,Z7207,Z2067,Z2067⟩,Z3337⟩,⟨⟨Z357,(R (R Z5308 u56 56) u120 120),Z357,Z357⟩,⟨Z1414,(R Z6404 u83 83),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z7513,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5604 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z6740,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7700,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,(R Z4003 u72 72)⟩,⟨⟨(R u20 Z1007 20),Z5771,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1836 44),Z6893,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z3047 u115 115) u121 121),(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5173,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1292 93),Z6062,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z7248,Z2161,Z2161⟩,Z3427⟩,⟨⟨(R u65 Z441 65),Z5466,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z6460,Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z7544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3710⟩,⟨⟨(R Z747 u16 16),(R (R Z5649 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z6800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2679 u84 84) u115 115) u120 120),Z7760,(R (R (R Z2679 u84 84) u115 115) u120 120),(R (R (R Z2679 u84 84) u115 115) u120 120)⟩,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z5811 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z6986,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3087,(R Z4828 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z4872 u56 56) u72 72) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1146,(R (R Z5857 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1951,(R Z7101 u83 83),Z1951,Z1951⟩,Z3209⟩,⟨⟨Z281,Z5232,Z281,Z281⟩,⟨Z1347,Z6200,Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z7335,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3505⟩,⟨⟨Z512,Z5526,Z512,Z512⟩,⟨(R u93 Z1493 93),Z6560,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7593 u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3811⟩,⟨⟨(R u20 Z897 20),Z5701,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1749,Z6829,Z1749,Z1749⟩,(R u49 Z2895 49),Z4527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u83 83),Z5976,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z1999,Z7143,Z1999,Z1999⟩,(R u64 Z3280 64)⟩,⟨⟨Z309,(R Z5286 u103 103),Z309,Z309⟩,⟨Z1386,(R Z6350 u83 83),Z1386,Z1386⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z7495 u83 83),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5570,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1528 93),Z6680,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7649,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3873⟩,⟨⟨(R u20 Z995 20),Z5740,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1818,Z6852,Z1818,Z1818⟩,(R Z2995 u121 121),(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5143,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,Z6006,Z1229,Z1229⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7218 u83 83),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3359⟩,⟨⟨Z365,(R (R Z5427 u56 56) u120 120),Z365,Z365⟩,⟨(R u20 Z1422 20),(R Z6416 u83 83),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2319 109),Z7519,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3642⟩,⟨⟨Z671,(R Z5625 u103 103),Z671,Z671⟩,⟨(R u29 Z1566 29),Z6758,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u114 Z2574 114),Z7709,(R u114 Z2574 114),(R u114 Z2574 114)⟩,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5783 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6948,Z1848,Z1848⟩,Z3052,(R Z4803 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5183 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z6078,Z1315,Z1315⟩,⟨(R Z2185 u108 108),Z7269,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3452⟩,⟨⟨Z459,Z5476,Z459,Z459⟩,⟨(R u29 Z1468 29),Z6496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z7559,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3729⟩,⟨⟨(R u80 Z758 80),(R (R Z5659 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1627 u16 16),(R Z6807 u83 83),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2742,Z7805,Z2742,Z2742⟩,(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z1119,Z5816,Z1119,Z1119⟩,⟨(R (R (R Z1920 u97 97) u103 103) u117 117),Z6993,(R (R (R Z1920 u97 97) u103 103) u117 117),(R (R (R Z1920 u97 97) u103 103) u117 117)⟩,(R (R Z3101 u108 108) u128 128),(R Z4835 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R (R Z5864 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1962,Z7112,Z1962,Z1962⟩,(R Z3258 u128 128)⟩,⟨⟨Z293,Z5252,Z293,Z293⟩,⟨Z1355,Z6214,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z7347,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3530⟩,⟨⟨(R Z537 u12 12),Z5537,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,Z6584,Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R Z7620 u83 83),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3830⟩,⟨⟨(R u114 Z927 114),Z5712,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u114 Z1755 114),Z6834,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2965,(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,Z5072,Z87,Z87⟩,⟨(R Z1200 u83 83),Z5982,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2032,Z7167,Z2032,Z2032⟩,Z3319⟩,⟨⟨Z340,(R Z5291 u103 103),Z340,Z340⟩,⟨Z1402,Z6358,Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z7502,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5579,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1533 93),Z6720,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),Z7661,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3879⟩,⟨⟨(R u20 Z999 20),(R (R Z5748 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1823 44),Z6869,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z3018,(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5153 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6016,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2116 109),Z7227,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3393⟩,⟨⟨(R Z374 u16 16),Z5440,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u20 Z1431 20),(R Z6430 u83 83),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2323 109),Z7528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3671⟩,⟨⟨(R Z695 u16 16),(R (R Z5634 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z6768,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z7725,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4047 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,(R Z6961 u83 83),Z1856,Z1856⟩,(R u44 Z3066 44),(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5188 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R Z6118 u83 83),Z1324,Z1324⟩,⟨Z2189,Z7308,Z2189,Z2189⟩,Z3458⟩,⟨⟨(R Z481 u12 12),Z5489,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1474 29),Z6512,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z7570 u83 83),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5668 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1654 u128 128),(R Z6812 u83 83),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2757 u50 50) u56 56),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨Z1125,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1125,Z1125⟩,⟨Z1930,(R Z7040 u83 83),Z1930,Z1930⟩,(R u45 (R u29 Z3121 29) 45),(R Z4843 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4856 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,(R (R Z5839 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1941,Z7084,Z1941,Z1941⟩,Z3158⟩,⟨⟨Z249,(R (R Z5218 u56 56) u120 120),Z249,Z249⟩,⟨Z1332,Z6146,Z1332,Z1332⟩,⟨(R u44 Z2198 44),Z7318,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3465⟩,⟨⟨(R u76 Z497 76),Z5501,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1485 93),Z6540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z7580 u83 83),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3763⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1712,Z6819,Z1712,Z1712⟩,(R (R Z2784 u117 117) u120 120),(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,(R (R Z5870 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1973,Z7124,Z1973,Z1973⟩,(R u64 Z3267 64)⟩,⟨⟨Z298,(R (R Z5264 u56 56) u120 120),Z298,Z298⟩,⟨Z1362,Z6252,Z1362,Z1362⟩,⟨(R u44 Z2248 44),Z7375,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3542⟩,⟨⟨(R u76 Z544 76),Z5554,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z6616,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z7635,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3854⟩,⟨⟨Z954,(R (R (R Z5728 u56 56) u103 103) u120 120),Z954,Z954⟩,⟨Z1786,Z6843,Z1786,Z1786⟩,Z2985,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5110,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1206 20),Z5988,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2043,(R Z7202 u83 83),Z2043,Z2043⟩,Z3328⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5305,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1411 u83 83),Z6380,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2312 45),Z7509,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5593,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7692,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u20 Z1004 20),(R (R Z5757 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1832 44),Z6876,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3035,(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z5162,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u29 Z1267 29),(R Z6052 u83 83),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),Z7240,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3413⟩,⟨⟨(R u1 Z408 1),Z5459,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1446,Z6452,Z1446,Z1446⟩,⟨Z2329,Z7541,Z2329,Z2329⟩,Z3682⟩,⟨⟨Z724,Z5646,Z724,Z724⟩,⟨(R u93 Z1591 93),Z6795,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u20 Z2648 20),Z7742,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z4183⟩,⟨⟨Z1107,Z5800,Z1107,Z1107⟩,⟨(R Z1866 u108 108),Z6976,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u44 Z3072 44),(R (R (R Z4822 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,(R (R Z5848 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1947,(R Z7096 u83 83),Z1947,Z1947⟩,(R Z3206 u128 128)⟩,⟨⟨Z263,Z5229,Z263,Z263⟩,⟨Z1343,(R Z6184 u83 83),Z1343,Z1343⟩,⟨Z2231,Z7332,Z2231,Z2231⟩,Z3496⟩,⟨⟨(R u76 Z501 76),(R (R Z5505 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),Z6552,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R Z7588 u83 83),Z2382,Z2382⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5698 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1735 u50 50),Z6824,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R (R (R Z2834 u103 103) u115 115) u117 117) u120 120),(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,Z5958,Z1184,Z1184⟩,⟨Z1980,Z7135,Z1980,Z1980⟩,(R u64 Z3274 64)⟩,⟨⟨Z303,(R (R Z5281 u56 56) u120 120),Z303,Z303⟩,⟨Z1381,Z6274,Z1381,Z1381⟩,⟨(R u44 Z2256 44),(R Z7491 u83 83),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3572⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),Z6660,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7643,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3861⟩,⟨⟨(R u20 Z992 20),Z5735,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z1814 u97 97) u103 103) u115 115),Z6848,(R (R (R Z1814 u97 97) u103 103) u115 115),(R (R (R Z1814 u97 97) u103 103) u115 115)⟩,(R u114 Z2989 114),(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5124,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1213 20),Z5996,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7209,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3341⟩,⟨⟨Z359,(R (R Z5309 u56 56) u120 120),Z359,Z359⟩,⟨(R u20 Z1415 20),(R Z6406 u83 83),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2316 109),Z7514,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3637⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5613 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z6742,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7702,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u20 Z1008 20),Z5772,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1838 44),(R Z6904 u83 83),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z3048 u121 121),(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5174 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1304 u81 81) u121 121),Z6066,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2172,Z7251,Z2172,Z2172⟩,Z3428⟩,⟨⟨(R u65 Z446 65),(R (R Z5469 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1455 76),Z6470,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2333 45),Z7552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3719⟩,⟨⟨(R Z748 u16 16),Z5650,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z6801,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4247⟩,⟨⟨Z1116,(R (R Z5812 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1871,Z6987,Z1871,Z1871⟩,Z3093,(R Z4831 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4873 u72 72),Z35,Z35⟩,⟨Z1147,(R (R Z5858 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1953,(R Z7104 u83 83),Z1953,Z1953⟩,Z3211⟩,⟨⟨Z283,Z5234,Z283,Z283⟩,⟨Z1348,Z6204,Z1348,Z1348⟩,⟨(R Z2237 u108 108),Z7337,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3525⟩,⟨⟨Z531,Z5527,Z531,Z531⟩,⟨(R u93 Z1494 93),Z6578,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z7599 u83 83),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3813⟩,⟨⟨Z900,(R (R Z5702 u56 56) u120 120),Z900,Z900⟩,⟨(R u114 Z1750 114),Z6830,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2946,(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u83 83),(R Z5978 u83 83),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2001,Z7146,Z2001,Z2001⟩,(R u64 Z3283 64)⟩,⟨⟨Z310,(R Z5287 u103 103),Z310,Z310⟩,⟨Z1390,(R Z6352 u83 83),Z1390,Z1390⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7496 u83 83),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3594⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5571,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1530 93),Z6692,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),Z7652,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3874⟩,⟨⟨(R u20 Z996 20),(R (R Z5743 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u44 Z1820 44),Z6854,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2999,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5144 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6008,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7219 u83 83),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3361⟩,⟨⟨Z366,Z5434,Z366,Z366⟩,⟨(R u20 Z1424 20),(R Z6420 u83 83),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),Z7523,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3644⟩,⟨⟨(R Z692 u16 16),(R Z5627 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z6761,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z7719,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4031 u72 72)⟩,⟨⟨(R u29 Z1056 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z6951,Z1850,Z1850⟩,(R u44 Z3055 44),(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5185,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,Z6080,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z7278,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3454⟩,⟨⟨Z465,(R (R Z5477 u56 56) u120 120),Z465,Z465⟩,⟨(R u29 Z1470 29),Z6500,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R Z7567 u83 83),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3730⟩,⟨⟨Z776,Z5660,Z776,Z776⟩,⟨(R u80 Z1640 80),(R Z6808 u83 83),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2754,Z7809,Z2754,Z2754⟩,Z4363⟩,⟨⟨Z1121,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1121,Z1121⟩,⟨Z1924,Z6995,Z1924,Z1924⟩,(R (R Z3103 u108 108) u128 128),(R Z4838 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4880 u72 72) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R (R Z5865 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1963,Z7114,Z1963,Z1963⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z294 u72 72),Z5253,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,Z6216,Z1356,Z1356⟩,⟨(R u44 Z2243 44),Z7353,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3531⟩,⟨⟨(R u76 Z539 76),(R (R Z5538 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z6592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z7624 u83 83),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3843⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5713 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1756,Z6836,Z1756,Z1756⟩,(R Z2967 u50 50),(R Z4591 u103 103)⟩⟩,⟨⟨⟨Z88,Z5093,Z88,Z88⟩,⟨Z1201,Z5983,Z1201,Z1201⟩,⟨Z2034,(R Z7175 u83 83),Z2034,Z2034⟩,Z3320⟩,⟨⟨Z343,(R (R Z5294 u56 56) u120 120),Z343,Z343⟩,⟨(R Z1407 u83 83),Z6362,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2299 45),Z7503,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3615⟩,⟨⟨(R u76 Z605 76),(R (R Z5581 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1534 93),Z6723,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R u49 Z2505 49) u50 50),Z7675,(R (R u49 Z2505 49) u50 50),(R (R u49 Z2505 49) u50 50)⟩,Z3880⟩,⟨⟨(R u20 Z1000 20),(R (R Z5749 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1826 44),Z6870,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3020,Z4731⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5157 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6020,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z7229,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3395⟩,⟨⟨(R Z375 u16 16),Z5449,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1440,(R Z6432 u83 83),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z7531,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3672⟩,⟨⟨Z696,Z5638,Z696,Z696⟩,⟨(R u93 Z1581 93),Z6773,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z7733,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4147⟩,⟨⟨(R u93 Z1082 93),(R Z5793 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R Z6963 u83 83),Z1857,Z1857⟩,(R u44 Z3068 44),(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5189 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z6122,Z1327,Z1327⟩,⟨(R u44 Z2191 44),Z7309,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3460⟩,⟨⟨(R Z483 u12 12),(R (R Z5490 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1476 29),Z6514,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),(R Z7572 u83 83),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3737⟩,⟨⟨(R u80 Z813 80),Z5675,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6813 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u114 Z2777 114),Z4415⟩,⟨⟨Z1132,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1132,Z1132⟩,⟨Z1934,Z7042,Z1934,Z1934⟩,(R u45 (R u29 Z3124 29) 45),(R (R (R Z4845 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4859 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z5841,Z1137,Z1137⟩,⟨Z1943,Z7087,Z1943,Z1943⟩,(R u64 Z3169 64)⟩,⟨⟨Z258,Z5220,Z258,Z258⟩,⟨Z1335,Z6148,Z1335,Z1335⟩,⟨(R u44 Z2199 44),(R Z7321 u83 83),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3467⟩,⟨⟨(R u76 Z498 76),Z5502,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1486 93),Z6546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z7582 u83 83),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6820,Z1723,Z1723⟩,Z2787,Z4471⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1173,(R (R Z5871 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1974,Z7125,Z1974,Z1974⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z299 u72 72),Z5267,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,Z6256,Z1368,Z1368⟩,⟨(R u44 Z2250 44),Z7385,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3563⟩,⟨⟨(R u76 Z545 76),(R (R Z5555 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1506 29),Z6620,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z7637,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3855⟩,⟨⟨Z962,Z5732,Z962,Z962⟩,⟨Z1789,Z6844,Z1789,Z1789⟩,(R u114 Z2986 114),(R Z4639 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5111 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1207 20),Z5990,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2045,Z7203,Z2045,Z2045⟩,Z3333⟩,⟨⟨Z354,Z5306,Z354,Z354⟩,⟨(R Z1412 u83 83),Z6382,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2313 109),Z7510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5594 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z6737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7694,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,(R Z3991 u72 72)⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1833 44),Z6887,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3044,(R Z4775 u72 72)⟩⟩,⟨⟨⟨Z154,(R Z5167 u103 103),Z154,Z154⟩,⟨(R u93 Z1281 93),Z6054,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z7242,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3417⟩,⟨⟨Z429,(R (R Z5460 u56 56) u120 120),Z429,Z429⟩,⟨(R u76 Z1449 76),Z6454,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2330 45),Z7542,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3684⟩,⟨⟨(R Z745 u16 16),(R (R Z5647 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),Z6797,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2649 u50 50) u56 56),Z7743,(R (R Z2649 u50 50) u56 56),(R (R Z2649 u50 50) u56 56)⟩,Z4187⟩,⟨⟨Z1108,(R (R Z5803 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1868 u108 108),Z6982,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3080,(R Z4823 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u72 72) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R (R Z5849 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1948,(R Z7097 u83 83),Z1948,Z1948⟩,(R Z3207 u128 128)⟩,⟨⟨Z267,Z5230,Z267,Z267⟩,⟨Z1344,Z6186,Z1344,Z1344⟩,⟨Z2232,Z7333,Z2232,Z2232⟩,Z3500⟩,⟨⟨Z504,Z5516,Z504,Z504⟩,⟨(R u93 Z1490 93),Z6556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z7591 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3797⟩,⟨⟨Z883,Z5699,Z883,Z883⟩,⟨(R Z1736 u50 50),Z6826,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R (R (R Z2836 u103 103) u115 115) u117 117) u120 120),Z4519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5964,Z1190,Z1190⟩,⟨Z1984,Z7139,Z1984,Z1984⟩,(R u64 Z3276 64)⟩,⟨⟨Z306,Z5282,Z306,Z306⟩,⟨Z1382,Z6280,Z1382,Z1382⟩,⟨(R u44 Z2263 44),(R Z7492 u83 83),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5565 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1510 29),Z6664,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2470 80),Z7644,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3866⟩,⟨⟨(R u20 Z993 20),Z5738,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6850,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u114 Z2990 114),Z4667⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5133,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1215,Z5998,Z1215,Z1215⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7216 u83 83),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3352⟩,⟨⟨Z360,Z5420,Z360,Z360⟩,⟨Z1417,(R Z6408 u83 83),Z1417,Z1417⟩,⟨(R u109 Z2317 109),Z7516,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5621 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6752,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7706,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,(R Z4009 u72 72)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5775 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,Z6906,Z1845,Z1845⟩,(R (R Z3049 u115 115) u121 121),(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5178,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1307,Z6068,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z7259,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3430⟩,⟨⟨(R u65 Z452 65),(R Z5473 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1458 76),Z6472,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2334 45),Z7554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3725⟩,⟨⟨Z750,Z5651,Z750,Z750⟩,⟨Z1606,Z6803,Z1606,Z1606⟩,⟨(R u49 Z2688 49),Z7774,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4251⟩,⟨⟨Z1117,(R (R Z5813 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u45 Z1873 45),Z6989,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z3099 u108 108) u128 128),(R Z4833 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4874 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R (R Z5859 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1954,Z7107,Z1954,Z1954⟩,(R u64 Z3216 64)⟩,⟨⟨Z290,Z5242,Z290,Z290⟩,⟨Z1353,Z6210,Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z7341,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3527⟩,⟨⟨(R Z534 u12 12),(R (R Z5528 u56 56) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z6580,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z7606 u83 83),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3817⟩,⟨⟨(R Z908 u50 50),(R (R Z5703 u56 56) u120 120),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1751,Z6831,Z1751,Z1751⟩,Z2959,Z4547⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5069 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,(R Z5980 u83 83),Z1198,Z1198⟩,⟨Z2002,Z7148,Z2002,Z2002⟩,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨Z315,(R (R (R Z5288 u56 56) u103 103) u120 120),Z315,Z315⟩,⟨Z1393,Z6354,Z1393,Z1393⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7498 u83 83),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3595⟩,⟨⟨(R u76 Z599 76),(R (R Z5573 u56 56) u120 120),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1531 93),Z6713,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z7654,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3875⟩,⟨⟨(R u20 Z997 20),Z5745,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,Z6857,Z1821,Z1821⟩,Z3006,(R (R Z4711 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5145,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6010,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z2084 45),(R Z7221 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3375⟩,⟨⟨Z369,Z5438,Z369,Z369⟩,⟨Z1426,(R Z6426 u83 83),Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z7525,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3647⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),(R Z6766 u83 83),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z7720,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z1065,(R (R Z5785 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1851,Z6956,Z1851,Z1851⟩,(R u64 (R u44 Z3058 44) 64),(R Z4808 u72 72)⟩⟩,⟨⟨⟨Z218,Z5186,Z218,Z218⟩,⟨Z1322,Z6082,Z1322,Z1322⟩,⟨Z2187,Z7280,Z2187,Z2187⟩,Z3455⟩,⟨⟨Z476,Z5478,Z476,Z476⟩,⟨(R u29 Z1472 29),Z6504,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),(R Z7568 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3732⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5661,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u80 Z1646 80),(R Z6809 u83 83),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2755 u50 50) u56 56),Z7835,(R (R Z2755 u50 50) u56 56),(R (R Z2755 u50 50) u56 56)⟩,Z4367⟩,⟨⟨Z1122,(R Z5823 u103 103),Z1122,Z1122⟩,⟨Z1925,Z7003,Z1925,Z1925⟩,(R (R Z3104 u108 108) u128 128),(R (R Z4841 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4882 u72 72) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1169,Z5866,Z1169,Z1169⟩,⟨Z1965,Z7118,Z1965,Z1965⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z295 u72 72),(R (R Z5254 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,Z6224,Z1357,Z1357⟩,⟨(R u44 Z2244 44),Z7356,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3533⟩,⟨⟨(R u76 Z541 76),Z5540,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z6606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z7625 u83 83),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3847⟩,⟨⟨(R u20 Z941 20),Z5720,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1760 u97 97),Z6839,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2972 u50 50),(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5097,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1202 20),Z5984,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2035,Z7176,Z2035,Z2035⟩,Z3323⟩,⟨⟨(R Z347 u72 72),Z5297,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1408 u83 83),Z6370,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2304 45),Z7504,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5582 u56 56) u120 120),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1535 93),Z6725,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z7676,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3881⟩,⟨⟨(R u20 Z1001 20),Z5750,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u44 Z1827 44),Z6871,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3023,(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z5158,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨(R (R Z2133 u97 97) u121 121),Z7230,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3397⟩,⟨⟨(R Z377 u16 16),(R (R Z5450 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u76 Z1442 76),(R Z6436 u83 83),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2325 109),Z7533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3675⟩,⟨⟨Z714,(R (R Z5639 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1582 93),Z6774,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z7735,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4155⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z5795 u103 103),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1860,(R Z6968 u83 83),Z1860,Z1860⟩,(R u64 (R u44 Z3069 44) 64),(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5192,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,Z6123,Z1328,Z1328⟩,⟨(R u44 Z2192 44),Z7311,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3462⟩,⟨⟨(R u76 Z488 76),Z5491,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z6524,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z7575 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3738⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5676 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6815 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u114 Z2778 114),Z4419⟩,⟨⟨Z1133,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1133,Z1133⟩,⟨Z1936,Z7064,Z1936,Z1936⟩,(R u45 (R u29 Z3125 29) 45),(R Z4846 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4862 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5843 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1945,Z7089,Z1945,Z1945⟩,Z3183⟩,⟨⟨Z261,Z5221,Z261,Z261⟩,⟨Z1337,Z6150,Z1337,Z1337⟩,⟨Z2215,(R Z7322 u83 83),Z2215,Z2215⟩,Z3489⟩,⟨⟨(R u76 Z499 76),(R (R Z5503 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),Z6548,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R Z7583 u83 83),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5689 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u50 50),Z6821,(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2803,(R Z4483 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,Z5954,Z1178,Z1178⟩,⟨Z1975,Z7128,Z1975,Z1975⟩,(R u64 Z3270 64)⟩,⟨⟨Z300,(R (R Z5273 u56 56) u120 120),Z300,Z300⟩,⟨Z1374,Z6263,Z1374,Z1374⟩,⟨(R u44 Z2253 44),(R Z7489 u83 83),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3564⟩,⟨⟨(R u76 Z546 76),(R Z5560 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z6654,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z7638,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3856⟩,⟨⟨(R u20 Z990 20),Z5733,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1800,Z6845,Z1800,Z1800⟩,(R u114 Z2987 114),(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5122,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,Z5992,Z1209,Z1209⟩,⟨Z2048,Z7204,Z2048,Z2048⟩,Z3335⟩,⟨⟨Z356,(R (R Z5307 u56 56) u120 120),Z356,Z356⟩,⟨Z1413,(R Z6402 u83 83),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5603,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),Z6738,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7699,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,(R Z3995 u72 72)⟩,⟨⟨(R u20 Z1006 20),(R (R Z5770 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1835 44),Z6889,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z3046 u115 115) u121 121),(R (R (R Z4780 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1286 93),Z6058,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z7243,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3422⟩,⟨⟨(R u65 Z440 65),Z5464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1451 76),Z6458,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2331 45),Z7543,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3688⟩,⟨⟨(R Z746 u16 16),(R (R Z5648 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z6798,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u114 Z2668 114),Z7754,(R u114 Z2668 114),(R u114 Z2668 114)⟩,Z4207⟩,⟨⟨Z1111,(R (R Z5807 u56 56) u120 120),Z1111,Z1111⟩,⟨(R Z1869 u108 108),Z6984,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3082,(R Z4825 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4871 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R (R Z5853 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1950,(R Z7099 u83 83),Z1950,Z1950⟩,(R Z3208 u128 128)⟩,⟨⟨Z270,(R (R Z5231 u56 56) u120 120),Z270,Z270⟩,⟨Z1346,Z6198,Z1346,Z1346⟩,⟨Z2235,Z7334,Z2235,Z2235⟩,Z3503⟩,⟨⟨Z510,(R (R Z5517 u56 56) u120 120),Z510,Z510⟩,⟨(R u93 Z1491 93),Z6558,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),(R Z7592 u83 83),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3799⟩,⟨⟨(R u20 Z894 20),Z5700,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1737 u50 50),Z6827,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R (R Z2837 u103 103) u117 117) u120 120),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u83 83),Z5974,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z1998,Z7141,Z1998,Z1998⟩,(R u64 Z3277 64)⟩,⟨⟨Z308,Z5284,Z308,Z308⟩,⟨Z1383,Z6284,Z1383,Z1383⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7493 u83 83),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3589⟩,⟨⟨(R u76 Z593 76),(R (R Z5568 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z6676,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),Z7646,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3868⟩,⟨⟨(R u20 Z994 20),(R (R Z5739 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R Z1817 u97 97) u103 103) u115 115),Z6851,(R (R (R Z1817 u97 97) u103 103) u115 115),(R (R (R Z1817 u97 97) u103 103) u115 115)⟩,Z2991,(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5134 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1218 20),Z6000,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7217 u83 83),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3355⟩,⟨⟨Z363,Z5426,Z363,Z363⟩,⟨(R u20 Z1418 20),(R Z6412 u83 83),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z7517,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5622,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6755,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7707,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,(R Z4015 u72 72)⟩,⟨⟨Z1042,(R (R Z5779 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1847,Z6947,Z1847,Z1847⟩,(R (R Z3051 u115 115) u121 121),(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5179 u56 56) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1310,Z6070,Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z7266,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3451⟩,⟨⟨Z455,Z5474,Z455,Z455⟩,⟨(R Z1461 u84 84),Z6474,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2335 45),Z7558,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3726⟩,⟨⟨(R u80 Z755 80),Z5658,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),(R Z6806 u83 83),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2734,Z7782,Z2734,Z2734⟩,(R Z4339 u103 103)⟩,⟨⟨Z1118,Z5814,Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z6992,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3100 u128 128),(R (R (R Z4834 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4877 u72 72) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1149,(R (R Z5863 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1957,Z7110,Z1957,Z1957⟩,Z3237⟩,⟨⟨Z292,(R (R Z5243 u56 56) u120 120),Z292,Z292⟩,⟨Z1354,Z6212,Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z7343,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3528⟩,⟨⟨(R Z536 u12 12),(R Z5534 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z6582,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z7618 u83 83),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3823⟩,⟨⟨Z926,(R (R Z5704 u56 56) u120 120),Z926,Z926⟩,⟨(R u114 Z1752 114),Z6833,(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2962,Z4551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u83 83),Z5981,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2030,Z7161,Z2030,Z2030⟩,Z3317⟩,⟨⟨Z320,(R Z5290 u103 103),Z320,Z320⟩,⟨Z1396,Z6356,Z1396,Z1396⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7501,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5577 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1532 93),Z6719,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),Z7658,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3876⟩,⟨⟨(R u20 Z998 20),(R (R Z5747 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,Z6858,Z1822,Z1822⟩,Z3009,(R (R Z4715 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5150,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6012,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),(R Z7222 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3392⟩,⟨⟨Z372,(R (R Z5439 u56 56) u120 120),Z372,Z372⟩,⟨(R u20 Z1428 20),(R Z6428 u83 83),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3649⟩,⟨⟨(R Z694 u16 16),(R Z5629 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),Z6767,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),Z7724,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4043 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5786,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z6959 u83 83),Z1854,Z1854⟩,(R u64 (R u44 Z3064 44) 64),(R (R (R Z4809 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5187 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z6102,Z1323,Z1323⟩,⟨(R Z2188 u108 108),(R Z7307 u83 83),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨Z478,(R (R (R Z5484 u56 56) u103 103) u120 120),Z478,Z478⟩,⟨(R u29 Z1473 29),Z6510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z7569 u83 83),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3733⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5667,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1649 80),(R Z6810 u83 83),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2756 u50 50) u56 56),(R Z4391 u103 103)⟩,⟨⟨Z1124,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1124,Z1124⟩,⟨Z1927,Z7010,Z1927,Z1927⟩,(R u45 (R u29 Z3115 29) 45),(R Z4842 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4884 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1170,Z5868,Z1170,Z1170⟩,⟨Z1971,Z7120,Z1971,Z1971⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z296 u72 72),(R Z5260 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,(R Z6244 u83 83),Z1359,Z1359⟩,⟨(R u44 Z2245 44),Z7362,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3536⟩,⟨⟨(R u76 Z542 76),Z5541,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1503 29),Z6608,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z7633,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3850⟩,⟨⟨(R u20 Z942 20),(R (R Z5721 u56 56) u120 120),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1765,Z6840,Z1765,Z1765⟩,(R u114 Z2983 114),Z4615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5098 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z5986,Z1203,Z1203⟩,⟨Z2037,Z7178,Z2037,Z2037⟩,Z3325⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5299 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,Z6372,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z7506,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3617⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5583 u56 56) u120 120),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1536 93),Z6734,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z7688,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3885⟩,⟨⟨(R u20 Z1002 20),Z5752,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1829 44),Z6872,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z3031,(R Z4763 u72 72)⟩⟩,⟨⟨⟨Z141,Z5160,Z141,Z141⟩,⟨(R u29 Z1255 29),Z6046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z7235,Z2136,Z2136⟩,Z3399⟩,⟨⟨(R Z378 u16 16),Z5457,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1443,(R Z6440 u83 83),Z1443,Z1443⟩,⟨(R u109 Z2326 109),Z7537,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3679⟩,⟨⟨Z715,(R (R Z5643 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1583 93),(R Z6793 u83 83),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),Z7736,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4159 u103 103)⟩,⟨⟨Z1095,Z5797,Z1095,Z1095⟩,⟨Z1863,Z6971,Z1863,Z1863⟩,(R u64 Z3070 64),(R Z4815 u72 72)⟩⟩,⟨⟨⟨Z244,Z5213,Z244,Z244⟩,⟨Z1329,Z6126,Z1329,Z1329⟩,⟨(R u44 Z2196 44),Z7312,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3463⟩,⟨⟨(R u76 Z489 76),(R (R Z5495 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),Z6536,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),(R Z7578 u83 83),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3741⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5680 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6816 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u114 Z2779 114),Z4449⟩,⟨⟨Z1134,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1134,Z1134⟩,⟨Z1937,(R Z7082 u83 83),Z1937,Z1937⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4851 u72 72) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23474 ok23474)
