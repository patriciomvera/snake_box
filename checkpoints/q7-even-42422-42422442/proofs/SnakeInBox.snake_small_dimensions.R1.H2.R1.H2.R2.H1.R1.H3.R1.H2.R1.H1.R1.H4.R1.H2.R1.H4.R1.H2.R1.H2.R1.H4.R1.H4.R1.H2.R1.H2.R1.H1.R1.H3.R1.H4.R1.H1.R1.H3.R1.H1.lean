import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388959) (lf 639585922467348488) (lf 57349)) (node (lf 303139) (lf 918841537910636588) (lf 134153572876356) (lf 303139)) (node (lf 12953559197) (lf 9371810766343270563868) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 9371909865326282195008) (lf 8523603999) (lf 8523603999))) (node (node (lf 110511187370119) (lf 3457327) (lf 7674674273965792755724) (lf 110511187370119)) (node (lf 59926403964965) (lf 1080971125838446656) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 8264961087021922041886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 16845438984) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457404407816) (lf 3514795) (lf 1062927585975828494) (lf 10035389090457404407816)) (node (lf 132503030849709) (lf 9371648634557661675544) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323589) (lf 9298023798844391161900) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1130494776001740822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551489900678) (lf 1080953530968047640) (lf 11006902308) (lf 7896026205551489900678)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 7822284277342989189172) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 13153894427) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597579) (lf 70926084087873) (lf 101164197019656) (lf 1597579)) (node (lf 8412526040113556504708) (lf 900827139535339566) (lf 130855843250256) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 131951865233436) (lf 8523341879) (lf 8523341879)) (node (lf 15101313232) (lf 116561923440716) (lf 15101313232) (lf 15101313232))) (node (node (lf 3020136461) (lf 3277113) (lf 127552744914956) (lf 3020136461)) (node (lf 130304007577765) (lf 1135019264605519939) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 112160789856286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 882790748511567884) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 891794098670321684) (lf 83418980840616371656237060)) (node (lf 12282388627) (lf 94568200896536) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 139649520484396) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 1044925283906158628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 878307490923020316) (lf 7674674293757002055728) (lf 101715094446217)) (node (lf 1515703) (lf 7084261378811794538524) (lf 1515703) (lf 1515703)) (node (lf 778323) (lf 9371909858729212428340) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 13288824902) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 8707908112678497615880) (lf 11074084997)) (node (lf 11208532105) (lf 12080930868) (lf 15972958318) (lf 11208532105)) (node (lf 8657575999) (lf 7527046288075924013086) (lf 8657575999) (lf 8657575999)) (node (lf 1892547) (lf 131955623329876) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707908) (lf 3162439) (lf 8707610878401625505806) (lf 918828892453707908)) (node (lf 91276186993368266130636814) (lf 963886874261880899) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 9298113863140357341214) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 1130538755796418572) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7674593214670058078230) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 7084360455804573614104) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 8264961095818015064110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 1071947981182058534) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 846763051944411276) (lf 774708756708950046) (lf 134152230699056) (lf 846763051944411276)) (node (lf 516139) (lf 9297933718055750565916) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 9371846809433940754486) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 15570526312) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 90169349013516) (lf 4764917767)) (node (lf 15637880969) (lf 1144014369366499382) (lf 15637880969) (lf 15637880969)) (node (lf 680003) (lf 8264925058224903012382) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 9372026971011221946454) (lf 7852564549) (lf 7852564549))) (node (node (lf 122889) (lf 3359063) (lf 108861181181966) (lf 122889)) (node (lf 8781505959783715618958) (lf 1144046257687216240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 8855220876281263800364) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1071934784021946382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 8707908120375079010326) (lf 100615582834835)) (node (lf 65424767508503) (lf 105563317338136) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 123156980039726) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507191877809) (lf 1062946279485440048) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6509813789) (lf 1008895937332641822) (lf 127555697705016) (lf 6509813789)) (node (lf 2056363) (lf 8264952078723155656732) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 8265060184905422045248) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658419804) (lf 1130534364192292972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443547838) (lf 6789077433839769534472) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1008900880973979692) (lf 1044942874280263748) (lf 1400995)) (node (lf 16980091061) (lf 8855337961075482624028) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 9298239982621621616704) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004101) (lf 3244337) (lf 107761535320076) (lf 13490004101)) (node (lf 59926403915789) (lf 1144019869408149568) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 1130534357481406472) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3228009) (lf 6493992585651732906004) (lf 14161191059)) (node (lf 12953460909) (lf 7084261376612771282968) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323533) (lf 7896107278036934131756) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 10403102742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13745439023113) (lf 1143997876692082712) (lf 107763280150566) (lf 13745439023113)) (node (lf 35737953542169) (lf 8855392002071987912728) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068439) (lf 9371810779537410097204) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724904574675183108148) (lf 1130531062973005892) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1089541) (lf 3293443) (lf 108860778528776) (lf 1089541)) (node (lf 10847144907794593103878) (lf 13087653934) (lf 1044949471350030416) (lf 10847144907794593103878)) (node (lf 12953575607) (lf 8265096193911231774748) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 139651667968076) (lf 942181) (lf 942181))) (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 8707908114877520871436) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 14362001475) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 8855355976573503766558) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800420) (lf 1130517865075179532) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626131) (lf 3162487) (lf 127553281785876) (lf 99516339626131)) (node (lf 31339638579237) (lf 9371720692151699734552) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 8855446056262632734764) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 792724804284579878) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 828746454143238280) (lf 10469531676) (lf 9002839867066505691184) (lf 828746454143238280)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 9298239976024551850036) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 1130533262130511942) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 7674485122781442850828) (lf 13221601413)) (node (lf 12416508041) (lf 1080971125033140276) (lf 1071986462277091436) (lf 12416508041)) (node (lf 8657575985) (lf 8264916051025648255006) (lf 8657575985) (lf 8657575985)) (node (lf 1925283) (lf 138552827412566) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3375433) (lf 8560081961807954444302) (lf 9961448981879698046982)) (node (lf 131403519221931) (lf 1135023662652096579) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 9371909846634584522782) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 747682759824424974) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 101165136543766) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 8264952076524132401176) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 8265006131814288850990) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 137999850405926) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8117414155484147122316) (lf 864780749256523806) (lf 8781713125362212110384) (lf 8117414155484147122316)) (node (lf 1564861) (lf 7527055294175667142684) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 131953610063926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16510779576) (lf 16846274670) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 7231871351402665394188) (lf 11208302727)) (node (lf 1044936279761125512) (lf 918839882200670272) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 9372081019704308629600) (lf 16443580645) (lf 16443580645))) (node (node (lf 663567) (lf 3539287) (lf 8781587005880947834894) (lf 663567)) (node (lf 3288719405) (lf 6346382606463792283672) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 85221681659918) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 819738699561877528) (lf 6789194542823244169252) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8265096203806836424750) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 1107982275759226928) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 532511) (lf 1080950779504255006) (lf 8707908139066776682552) (lf 532511)) (node (lf 4362575925) (lf 7379517370382741323804) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 116561118134336) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 1130538762373087342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 70927023841377) (lf 738665114269679624) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1135001675037114412) (lf 129755660517446) (lf 10773348923200854310916)) (node (lf 9298023808193998979228) (lf 7896125283639350624284) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 123158724870216) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3473717) (lf 8707754992490189996044) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1080973874818842696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 7896071241543333707806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 698136016963354636) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 8707655917696434176020) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 7895918115857467949080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306960629901) (lf 7822338316140471222316) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291503) (lf 1130534358420930582) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301641) (lf 774708756574732316) (lf 114360350015526) (lf 31337759301641)) (node (lf 1405158271937314840) (lf 9298167903037351002136) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108007568553951382) (lf 7896125296833490157620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1130534361507938372) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9002947931467330224136) (lf 4630585349)) (node (lf 15503581351) (lf 1080971124630487086) (lf 130857453863016) (lf 15503581351)) (node (lf 12819292335) (lf 9298122869240100470812) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8265105227498765598796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093893) (lf 3408193) (lf 1098955283483230220) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 16107462768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551784008) (lf 1130531059214909452) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 117108525703317) (lf 3449251) (lf 9933160468) (lf 117108525703317)) (node (lf 64325255864357) (lf 7527055291976643887128) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 9372026947921477763116) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 1130511269750145062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253979) (lf 1008913529384468508) (lf 882802292578353200) (lf 253979)) (node (lf 12953526425) (lf 6420241642551826022428) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 105565330604086) (lf 1810635) (lf 1810635)) (node (lf 17114783959) (lf 138001997889606) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3359007) (lf 7674512144379207122956) (lf 1105927)) (node (lf 11879620745) (lf 900827140072210486) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 6641611579735509680158) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86871016292486) (lf 3440973) (lf 7674674275065304383502) (lf 86871016292486)) (node (lf 131403519221903) (lf 1080981565829988419) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 9298239963929923944478) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 1130504671069667342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 3539327) (lf 114359276273686) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 7527091320773662916632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 109962840309806) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279995991999184944) (lf 1130511270421233712) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 122606218043535) (lf 918823944785068062) (lf 107764488110136) (lf 122606218043535)) (node (lf 2056381) (lf 8855220867485170778140) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 8855401025763917086774) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1269888) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 747674512547692556) (lf 13355835527)) (node (lf 11745468587) (lf 954868685058244672) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128261) (lf 8264952079822667284510) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 1130494775062216712) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435924489) (lf 3473755) (lf 127552879132686) (lf 5435924489)) (node (lf 7583703087) (lf 7084252369413516525592) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114947084) (lf 7379517379178834346028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 792718756500865044) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 918817891968114712) (lf 101166076067876) (lf 118208171532435)) (node (lf 135802102669463) (lf 9298059816646293913624) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 8855446057362144362542) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085497268139327664) (lf 12349300792) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6509797401) (lf 1144003926154002462) (lf 108864805060676) (lf 6509797401)) (node (lf 4094074925) (lf 7379562406379015110684) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 138551351017536) (lf 14832738461) (lf 14832738461)) (node (lf 1139548160517701820) (lf 6493884492663606050824) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335431) (lf 70927023611969) (lf 7674638242969750470664) (lf 1335431)) (node (lf 15369347237) (lf 1144021519279570988) (lf 13288603718) (lf 15369347237)) (node (lf 4362592287) (lf 9371864809538799108124) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 8855392028460266979400) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476787339) (lf 3506487) (lf 8781587004781436207116) (lf 11476787339)) (node (lf 130304007577771) (lf 954875276826345539) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789314) (lf 9371810767442782191646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3285391) (lf 828743703887020052) (lf 46732801155093)) (node (lf 7717953587) (lf 9371657641756916432920) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 828752501791981604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410057) (lf 810737553593761820) (lf 130853024677926) (lf 3825410057)) (node (lf 12953526455) (lf 6346391615862070296604) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 131953475846196) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 138001863671876) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 130851011411976) (lf 4630683653)) (node (lf 127005875364007) (lf 864790088998453300) (lf 134156257230956) (lf 127005875364007)) (node (lf 17114325167) (lf 9298239962830412316700) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163))) (node (node (lf 918820095354028164) (lf 3178821) (lf 8781325797102559870990) (lf 918820095354028164)) (node (lf 26941189316623) (lf 16912449603) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101424440460528091144) (lf 139648580960286) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 1071941932861472780) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 3391869) (lf 1071938083765469204) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 8855220865286147522584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 7084369475098456277038) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 16845684774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 1134996726765027356) (lf 936845488106897456) (lf 1269899)) (node (lf 516157) (lf 94568469331996) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 109963377180726) (lf 1827019) (lf 1827019)) (node (lf 16577650871) (lf 1130533262801600592) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 82472767504396) (lf 4764803079)) (node (lf 15637717129) (lf 1080963977066709046) (lf 15637717129) (lf 15637717129)) (node (lf 106115490054320) (lf 7527055295275178770462) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258181) (lf 9371909876321398472788) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206178758790) (lf 3391829) (lf 7674728318260832927758) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 1135030259721961539) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 7379481350381815316524) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 936833944174329870) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 129752439291926) (lf 47832447049751)) (node (lf 1499191) (lf 8855256894083166552088) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 7896125293534955274286) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 11812429872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459918) (lf 10603749406) (lf 114361557975096) (lf 999903581552459918)) (node (lf 2056383) (lf 7084360458003596869660) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 109964048269376) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 1130534363923857512) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3506477) (lf 96766418878476) (lf 1122313)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 7084369466302363254814) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 1130511267736879112) (lf 15369543845) (lf 15369543845))) (node (node (lf 401417) (lf 3408225) (lf 8707908115977032499214) (lf 401417)) (node (lf 7583834161) (lf 7822122132363240767512) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871749) (lf 105564659515436) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 16845537300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6715326495144419672198) (lf 954852741401444376) (lf 127554355527716) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 8265060162915189489688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 7379517383576880857140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 891820488761327684) (lf 16443662515) (lf 16443662515))) (node (node (lf 532505) (lf 878297596391964716) (lf 936856483223175236) (lf 532505)) (node (lf 8389107757) (lf 7896071240443822080028) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 9371900858127027437632) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634747966) (lf 8781280757807751200776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155653) (lf 140204310388927) (lf 6789068426640514777096) (lf 155653)) (node (lf 319523) (lf 11544059948) (lf 135253084520516) (lf 319523)) (node (lf 16980123837) (lf 7527172387765978988572) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 8855446067257749012544) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3506479) (lf 8707691942095406694412) (lf 13490004103)) (node (lf 26941055082509) (lf 1135012670153392192) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 8855256897381701435422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3309923) (lf 1071934785230585870) (lf 1543675923)) (node (lf 12953460911) (lf 6346391613663047041048) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 9371810775139363586092) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 1130500273559961622) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551422750854) (lf 1134996726496591896) (lf 96768163708966) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 131951596797976) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8265006135112823734324) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 13154607172) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 14167680482237615964224) (lf 107761266884616) (lf 1335443)) (node (lf 1368103) (lf 918841538044854318) (lf 134154378182736) (lf 1368103)) (node (lf 4228243487) (lf 138548935098396) (lf 4228243487) (lf 4228243487)) (node (lf 15101296848) (lf 123158993305676) (lf 15101296848) (lf 15101296848))) (node (node (lf 5167620109) (lf 3359035) (lf 129751768203276) (lf 5167620109)) (node (lf 103915728511117) (lf 1144026463994478659) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 7822338308443889827870) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 891797947766325260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 3482023) (lf 114359142055956) (lf 86321931657363)) (node (lf 16308953267) (lf 8264916047727113371672) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 8265096202707324796972) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 1062939682415673380) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 828746454143238280) (lf 918820090991370268) (lf 101166881374256) (lf 828746454143238280)) (node (lf 12416639129) (lf 7526983236581629083676) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 8855446060660679245876) (lf 778315) (lf 778315)) (node (lf 69826975031351) (lf 16845946950) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 1044909888931430408) (lf 13221568645)) (node (lf 15637733541) (lf 12080144436) (lf 16375611508) (lf 15637733541)) (node (lf 4362543153) (lf 94568603549726) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 139652204838996) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3211591) (lf 6789194530728616263694) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1008922871206674499) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614601) (lf 9371900839435329765406) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908937) (lf 85221547442188) (lf 1908937) (lf 1908937))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 91269531746326) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 7379508360984463310872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 1130534359494672422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 990878240020267148) (lf 783715955963707422) (lf 135251742343216) (lf 990878240020267148)) (node (lf 417835) (lf 9371720694350722990108) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 7896125297933001785398) (lf 1728667) (lf 1728667)) (node (lf 16443580601) (lf 16846225512) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 8707601870102859120652) (lf 4765048839)) (node (lf 828759099600830600) (lf 900825489529700416) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 8855220868584682405918) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 9372081014206750490710) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288457225) (lf 3408215) (lf 114358739402766) (lf 3288457225)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9371729710346070769708) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1071941932995690510) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879251) (lf 783715955561054232) (lf 8781713111068560949270) (lf 118207768879251)) (node (lf 65424633258023) (lf 7822284261949826400280) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 131953073193006) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 1071953475719790619) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253977) (lf 1008893184392585246) (lf 129754720993336) (lf 253977)) (node (lf 2056347) (lf 8855247889082935050268) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 8855355995265201438784) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658419772) (lf 1130537662727225452) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1106053) (lf 1148555359906676926) (lf 7305586267904576503816) (lf 1106053)) (node (lf 1466531) (lf 1008913530458210348) (lf 114362497499206) (lf 1466531)) (node (lf 12684992669) (lf 9298059818845317169180) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 9372081002112122585152) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490135177) (lf 3375413) (lf 8707745985290935238668) (lf 13490135177)) (node (lf 90671650296583557193433100) (lf 1144019866924638272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130538755527983112) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3260777) (lf 6789194534027151147028) (lf 12013723795)) (node (lf 16174686381) (lf 7526983234382605828120) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629957) (lf 8265042159511796252716) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 16845553686) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301653) (lf 734173611149213724) (lf 882796795020214310) (lf 31337759301653)) (node (lf 1405158271937331252) (lf 9298113859841822457880) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116066455) (lf 7896107282434980642868) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 1062957274601717828) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 872488965) (lf 3350935) (lf 891787501600555016) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1008901984982138926) (lf 1062963869859545168) (lf 10847144912192639614982)) (node (lf 12953575599) (lf 8855392004271011168284) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 7896161338824648720460) (lf 827427) (lf 827427))) (node (node (lf 95118293049483) (lf 3522875) (lf 9003074034455920082956) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 15033720928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 9298077834343338311710) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 10403020812) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 3252619) (lf 129752305074196) (lf 117108525670547)) (node (lf 31339638579221) (lf 6641611576436974796824) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 9298167914032467279916) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341934) (lf 1130500274633703462) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101165338640520) (lf 954848888547205148) (lf 828759097049808944) (lf 101165338640520)) (node (lf 12416622745) (lf 8855148809891132719132) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 9372026952319524274228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880279) (lf 1071965573368102982) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 78074720927756) (lf 11074183301)) (node (lf 15637880999) (lf 1135006073083625524) (lf 15637880999) (lf 15637880999)) (node (lf 96718788228421268288241712) (lf 8855211861385427648542) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 139652339056726) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3457353) (lf 8707655914397899292686) (lf 96217938911371)) (node (lf 97318524477583) (lf 1144030864524427348) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 8855446048566051340318) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1130494775464869902) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3441023) (lf 107762206408726) (lf 1237015)) (node (lf 134702322458773) (lf 8855247886883911794712) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 8855301942174068244526) (lf 14295916691) (lf 14295916691)) (node (lf 70926084153393) (lf 828759092217905179) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1302559) (lf 864777994370547742) (lf 9003074054247129382960) (lf 1302559)) (node (lf 1548467) (lf 95667980976156) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 138550679928886) (lf 1810525) (lf 1810525)) (node (lf 135256306679992) (lf 16375513115) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 7674593209172499939340) (lf 13355786375)) (node (lf 1044936280432230536) (lf 12886237248) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613893) (lf 7527082316872943042590) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 698134917183275016) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436219407) (lf 3359067) (lf 9002947934765865107470) (lf 5436219407)) (node (lf 62125695688749) (lf 6420169582758764707864) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 8855247897879028072492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 137998239793166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 864780748853870616) (lf 96768029491236) (lf 100615582834823)) (node (lf 101717107957911) (lf 9371810764144247308312) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 9371900848231422787630) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587504) (lf 96765613572123) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 794655) (lf 1080971123556745246) (lf 1044936277210497080) (lf 794655)) (node (lf 4362575917) (lf 100066027552796) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 117660629778496) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 130850474541083) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597573) (lf 70927023841345) (lf 7305658325498614562824) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1135001672419401772) (lf 130855172161606) (lf 10773348927598900822020)) (node (lf 1564735) (lf 8265060165114212745244) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 131954818023496) (lf 8657838173) (lf 8657838173))) (node (node (lf 9597722763) (lf 3522869) (lf 891789700623810572) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 1135017070347386952) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 8265006123018195828766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 698139315498287116) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3244397) (lf 9002803822876323872788) (lf 1220629)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7896125292435443646508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666995246) (lf 1130538756467507222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1677893641) (lf 774704902311346204) (lf 936839990548758566) (lf 1677893641)) (node (lf 106115288719541) (lf 9298239960631389061144) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 8855355988668131672116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 1130537660042870852) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 936823497874341896) (lf 2483134469)) (node (lf 15503646887) (lf 1135002774548742190) (lf 135255500439656) (lf 15503646887)) (node (lf 12819292319) (lf 9371909845535072895004) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 8855401037858544992332) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3473729) (lf 81373390077966) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 16107044931) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 123155906297886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 1062926485121359884) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190661) (lf 3187075) (lf 8707908119275567382548) (lf 99516071190661)) (node (lf 64325255864341) (lf 95667712540696) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 98967723868206) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202605) (lf 1130512369261789222) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1286299) (lf 1080953531236483100) (lf 108863462883376) (lf 1286299)) (node (lf 1581241) (lf 7084324429206577840156) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 8265006136212335362102) (lf 2056413) (lf 2056413)) (node (lf 17114783927) (lf 13959299099) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 81373255860236) (lf 1006706695)) (node (lf 15637815461) (lf 918834390481076278) (lf 15637815461) (lf 15637815461)) (node (lf 106115624304824) (lf 6715398556030482104350) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 138554572243056) (lf 1876069) (lf 1876069))) (node (node (lf 95667109314694) (lf 3457357) (lf 101164599672846) (lf 95667109314694)) (node (lf 131403384971407) (lf 1080987066810892384) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 9372026940224896368670) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 882790748645785614) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 3277185) (lf 8560226081394077073430) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 100065759117336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 7896107279136445759534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991998988336) (lf 891809493645049904) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 855771350710796430) (lf 918821190502998046) (lf 882806690624864312) (lf 855771350710796430)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8855446061760190873654) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 2056320) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 6789194529629104635916) (lf 11208417415)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 8855247890182446678046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 792718755695558664) (lf 15906676901) (lf 15906676901))) (node (node (lf 401421) (lf 3490139) (lf 129751902421006) (lf 401421)) (node (lf 4362477613) (lf 7379400274593406222360) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114897932) (lf 8264961094718503436332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 1130500273425743892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488007) (lf 10939990040) (lf 107763145932836) (lf 100615985488007)) (node (lf 135801968418967) (lf 112160387203096) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653250196) (lf 9298167915131978907694) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913395) (lf 16845832248) (lf 7986913395) (lf 7986913395))) (node (node (lf 532509) (lf 1144001175226966046) (lf 891820486949388356) (lf 532509)) (node (lf 4094074909) (lf 7527136358968959959068) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 139650862661696) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 7674476113383164837896) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 70926889525345) (lf 96766150443016) (lf 1597575)) (node (lf 12148056197) (lf 810743601377476654) (lf 1071965571556163654) (lf 12148056197)) (node (lf 8523358271) (lf 116558702215196) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 8855446071655795523656) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3522871) (lf 9002947933666353479692) (lf 13624270987)) (node (lf 130303739125901) (lf 1008918473160097859) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 109961766567966) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3342703) (lf 107762072190996) (lf 46732801187861)) (node (lf 12282405043) (lf 6715389545532692463640) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 123156845821996) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 882795697320525860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 819744752848519196) (lf 134151559610406) (lf 84122774184073)) (node (lf 106115288719513) (lf 6420178592157042720796) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 138550545711156) (lf 761931) (lf 761931)) (node (lf 16443416757) (lf 936857584546742342) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 134149546344456) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 878307492533633076) (lf 135255768875116) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 6420241643651337650206) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 9371954907919625748556) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3195205) (lf 90169483231246) (lf 918828891447050372)) (node (lf 61026184060967) (lf 16913031292) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 7896161313535881281566) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 1098963530625744908) (lf 1908965) (lf 1908965))) (node (node (lf 117108525670533) (lf 3416479) (lf 7674584207470803320854) (lf 117108525670533)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955422757064) (lf 7379517380278345973806) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913457) (lf 1130531060959739942) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 1134992876326379548) (lf 127555160834096) (lf 1286173)) (node (lf 499755) (lf 7895981168451274506268) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 7822320307239519846454) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1071971070926241872) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 8707538819708075819020) (lf 2617368583)) (node (lf 12416589961) (lf 1080971125167358006) (lf 12416589961) (lf 12416589961)) (node (lf 565315) (lf 95668115193886) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8855446079352376918102) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739465) (lf 3424597) (lf 107761669537806) (lf 1006739465)) (node (lf 8781505959783715651750) (lf 1135030264486920288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 95669054717996) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 10403037198) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 734173610880778264) (lf 130851950936086) (lf 84022336846697872777953286)) (node (lf 31339772796967) (lf 9297978751853001097240) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 8265060175009817395246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107217) (lf 16845766704) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 8560226100085774745656) (lf 8191210140077751713934)) (node (lf 1466539) (lf 7527082315773431414812) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 8265042170506912530496) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1130537662458789992) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4899151881) (lf 3359023) (lf 8707655913298387664908) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 1008913531800387648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 7527091324072197799966) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455))) (node (node (lf 663561) (lf 3440993) (lf 8781695092272004923406) (lf 663561)) (node (lf 11216124835161333678124) (lf 8264843990133075312664) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 112713566560397) (lf 7896071249239915102252) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1130531059751780372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 954846689523949592) (lf 129753378816036) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 8855355973274968883224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 8264961099116549947444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 936856480001851419) (lf 16577880275) (lf 16577880275))) (node (node (lf 794649) (lf 810742501865848876) (lf 127556503011396) (lf 794649)) (node (lf 8389107741) (lf 8265006121918684200988) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 8265105220901695832128) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186634616894) (lf 78074452492296) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 81372987424776) (lf 155655)) (node (lf 1351843) (lf 13087637548) (lf 13154385988) (lf 1351843)) (node (lf 12685058221) (lf 109961632350236) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 9298167925027583557696) (lf 17114603743) (lf 17114603743))) (node (node (lf 10268778629) (lf 3178801) (lf 828739305840508940) (lf 10268778629)) (node (lf 59926672416805) (lf 1135012667535679552) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 9297978755151535980574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1062934733338279944) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3178857) (lf 6789077440436839301140) (lf 10134659219)) (node (lf 16174686383) (lf 6420178589958019465240) (lf 16174686383) (lf 16174686383)) (node (lf 130306960662733) (lf 7527172396562072010796) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855504637150434525356) (lf 1130511268676403222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 792724802472640550) (lf 1253401)) (node (lf 31339772813337) (lf 138548666662936) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 8855301945472603127860) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 16845930564) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 3195139) (lf 8707745983091911983112) (lf 1597587)) (node (lf 10846928735012479320070) (lf 11678277678) (lf 135253889826896) (lf 10846928735012479320070)) (node (lf 8523341871) (lf 139648446742556) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 131955086458956) (lf 843877) (lf 843877))) (node (node (lf 5167751181) (lf 3391803) (lf 130851279847436) (lf 5167751181)) (node (lf 130304812916909) (lf 14228414548) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 7896125284738862252062) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1130512367516958732) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3195253) (lf 8707800032884510294036) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 8855211858086892765208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 8265105209906579554348) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 1071946881670430756) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84122707067016) (lf 918841536836894748) (lf 8560118009296671146032) (lf 84122707067016)) (node (lf 12953526453) (lf 86871887822876) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 9298167918430513791028) (lf 778267) (lf 778267)) (node (lf 13798732086116386390070) (lf 1130531063107223622) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 1098953084459974664) (lf 10000375941)) (node (lf 11879637129) (lf 1008905279020490804) (lf 16509829238) (lf 11879637129)) (node (lf 70922862534705) (lf 7822194193255813709854) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 123159664394326) (lf 1990891) (lf 1990891))) (node (node (lf 3154239495) (lf 3293511) (lf 7674638246268285353998) (lf 3154239495)) (node (lf 91277957943850287122169870) (lf 1080980469741125716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 8855401012569777553438) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 698139315632504846) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 96767089967126) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 1130537658029604902) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 990895282651873428) (lf 810734798842003486) (lf 11812208688) (lf 990895282651873428)) (node (lf 417819) (lf 6641611578635998052380) (lf 417819) (lf 417819)) (node (lf 2056395) (lf 8265060179407863906358) (lf 2056395) (lf 2056395)) (node (lf 16510779624) (lf 15838961772) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 738667313292935180) (lf 9597689991)) (node (lf 1044936280432230564) (lf 900827140743299136) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9298240000213807661152) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940873) (lf 3424599) (lf 8560226076996030562318) (lf 5435940873)) (node (lf 1450033) (lf 1144052852273938499) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 7084360466799689891884) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1130534357884059662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301511) (lf 810737553325326360) (lf 1062931984022339606) (lf 87421443301511)) (node (lf 65424633258007) (lf 8265006119719660945432) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 138550143057966) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 1071953478740197424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4362330137) (lf 1008913529518686238) (lf 130854232637496) (lf 4362330137)) (node (lf 9224227824150015983770) (lf 9297969746852769595420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 9298077853035035983936) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 138004548026476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 82472499068936) (lf 1138821)) (node (lf 1351717) (lf 1080958479508570156) (lf 8707800060372300988486) (lf 1351717)) (node (lf 16980091053) (lf 112160655638556) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 112163608428616) (lf 17114587295) (lf 17114587295))) (node (node (lf 900803497552822404) (lf 3391797) (lf 7674737324360576057356) (lf 900803497552822404)) (node (lf 90673421238059478307651620) (lf 13423370312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687899719) (lf 105563719991326) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 85221279006728) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3309929) (lf 7674638249566820237332) (lf 14161207443)) (node (lf 132504104607917) (lf 86871619387416) (lf 132504104607917) (lf 132504104607917)) (node (lf 121509793800333) (lf 8855337969871575646252) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 711654507528044572) (lf 7674737338654227218470) (lf 1677910025)) (node (lf 1405154423445291032) (lf 9371900836136794882072) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108007568553951430) (lf 8855337974269622157364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662549) (lf 1130533261996294212) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 114358336749576) (lf 1409359877)) (node (lf 12282355879) (lf 1008913530592428078) (lf 1071971069114302544) (lf 12282355879)) (node (lf 12953575583) (lf 9298113862040845713436) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 8265096220299510841420) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3350935) (lf 1062926486464200716) (lf 112710479093899)) (node (lf 8707709976289488486564) (lf 15033172035) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 9371864810638310735902) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 16845471756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657349) (lf 3277175) (lf 130851816718356) (lf 86321931657349)) (node (lf 64325255864371) (lf 6715398552731947221016) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965257) (lf 9371954890327439704108) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983726) (lf 1130504672680280102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101165338624136) (lf 963856087936163868) (lf 107763951239216) (lf 101165338624136)) (node (lf 1515701) (lf 9297870667660967264284) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 1130534361642156102) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 8707502790911056789516) (lf 13221666949)) (node (lf 15637733513) (lf 1135006070465912884) (lf 15637733513) (lf 15637733513)) (node (lf 106115557171377) (lf 9297933719155262193694) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 131956428636256) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3375437) (lf 8781442890692871716878) (lf 96217938911367)) (node (lf 131403519221927) (lf 1144030862041055299) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 9298167906335885885470) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 792718756098211854) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830433718291) (lf 3473791) (lf 7674737329858134196246) (lf 47830433718291)) (node (lf 6936804533563976614036) (lf 9371756720948718764056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 9298023799943902789678) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 828759096714264624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563215) (lf 878307491057238046) (lf 1062946277673500720) (lf 2080563215)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749)) (node (lf 16510681272) (lf 16846323828) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 91268860657676) (lf 10134610055)) (node (lf 1044936280432214152) (lf 12885450816) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 98966650126366) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 698136016694919176) (lf 15638241445) (lf 15638241445))) (node (node (lf 106505) (lf 3391835) (lf 9076734911060837531662) (lf 106505)) (node (lf 4362477615) (lf 6641530511643681980440) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 9297969755648862617644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 1130494775867523092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879239) (lf 864774695835664408) (lf 8707655926492527198244) (lf 118207768879239)) (node (lf 135802102669491) (lf 109961363914776) (lf 135802102669491) (lf 135802102669491)) (node (lf 990909030104334484) (lf 8265105211006091182126) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919390896) (lf 1130512370469748792) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6510092319) (lf 1134996726899245086) (lf 1062950675720011832) (lf 6510092319)) (node (lf 4362575901) (lf 8264961085922410414108) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 123158187999296) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703804) (lf 138004682244206) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138823) (lf 70927023743073) (lf 91268592222216) (lf 1138823)) (node (lf 12148121765) (lf 1135014320024813612) (lf 134153707094086) (lf 12148121765)) (node (lf 4362592311) (lf 8855355975473992138780) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 138551887888456) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476770955) (lf 3424567) (lf 114358605185036) (lf 11476770955)) (node (lf 97318390292645) (lf 1144024269602144328) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 8855301933377975222302) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1130484879725854732) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 3211631) (lf 792714906867990548) (lf 29139004497941)) (node (lf 3691421747) (lf 8855148807692109463576) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 8265060173910305767468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 137998776664086) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410069) (lf 878296495806578716) (lf 127554489745446) (lf 3825410069)) (node (lf 101717107974297) (lf 9372026936926361485336) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 9298077846437966217268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 1130538759554515012) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 127552476479496) (lf 4630618117)) (node (lf 15503515783) (lf 1135014320159031342) (lf 15570305128) (lf 15503515783)) (node (lf 17114325175) (lf 8855446047466539712540) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 9371909871923351961676) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3522881) (lf 6493929531958414721038) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 16107724912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 131951999451166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 1062934733606715404) (lf 1908967) (lf 1908967))) (node (node (lf 117108257235077) (lf 3219847) (lf 1044916486001197076) (lf 117108257235077)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 8264952088618760306734) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 936839992360697894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 1080949679992627228) (lf 114361021104176) (lf 1302683)) (node (lf 12953526425) (lf 7379472334386467536924) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 9298023804341949300790) (lf 1810587) (lf 1810587)) (node (lf 16577781975) (lf 13959913552) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 666609719254876172) (lf 1543577607)) (node (lf 12416491657) (lf 918834384642531382) (lf 12416491657) (lf 12416491657)) (node (lf 106115624304816) (lf 7084333437505344225310) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 139654083887216) (lf 7315726437) (lf 7315726437))) (node (node (lf 95668115988618) (lf 3490125) (lf 8707691943194918322190) (lf 95668115988618)) (node (lf 105015105872015) (lf 1080987068958376032) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044949476249747592) (lf 9372080983420424912926) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 891797947900542990) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 936831194455736342) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 7822239225953552613400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 8855337970971087274030) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 1130512369932877872) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 999886538786652302) (lf 918841536971112478) (lf 108863999754296) (lf 999886538786652302)) (node (lf 1564843) (lf 9371729701549977747484) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9298167919530025418806) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 1062977065811017832) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3440941) (lf 7231916387398939181068) (lf 13355901063)) (node (lf 15772000427) (lf 963875879145463872) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 9297969747952281223198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1130500272620437512) (lf 16443547845) (lf 16443547845))) (node (node (lf 663565) (lf 3318163) (lf 130851414065166) (lf 663565)) (node (lf 62126769446957) (lf 7526974227183351070744) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 7379562415175108132908) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 882790749048438804) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532423) (lf 10201096216) (lf 108862657576996) (lf 118208171532423)) (node (lf 135801968320663) (lf 7822338305145354944536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691))) (node (node (lf 794653) (lf 1144021518340046878) (lf 114362363281476) (lf 794653)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 8265096213702441074752) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 76974940848136) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 70926889525313) (lf 792708309798223880) (lf 1204363)) (node (lf 15369412773) (lf 819750800632234030) (lf 127557308317776) (lf 15369412773)) (node (lf 4228309039) (lf 117658213859356) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 9298239987019668127816) (lf 15101313244) (lf 15101313244))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 9076734909961325903884) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1008918479804039244) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035937878814244998) (lf 9298059819944828796958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 792718755963994124) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 882786899415564308) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 131952938975276) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 11007123492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094462613) (lf 864780749122306076) (lf 11141120038) (lf 101715094462613)) (node (lf 12953526455) (lf 6641539521041959993372) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 139650057355316) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 1130517868967493702) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 135249057988616) (lf 9463472261)) (node (lf 11879637157) (lf 918833290969448500) (lf 15838740588) (lf 11879637157)) (node (lf 9371810785588483047582) (lf 6715389548831227346974) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 9372081008709192351820) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3293509) (lf 7674593210272011567118) (lf 918828892453707914)) (node (lf 61026184060943) (lf 17046683715) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 8265096195010743402526) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 1130537656284774412) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136348821) (lf 3441021) (lf 90170020102166) (lf 117110136348821)) (node (lf 99517816152213) (lf 9371729699350954491928) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430988) (lf 100067235512366) (lf 131956429430988) (lf 131956429430988)) (node (lf 70926084202545) (lf 1062940781927301158) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1946329101) (lf 1144000075715338268) (lf 129754184122416) (lf 1946329101)) (node (lf 499739) (lf 8264916049926136627228) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 8855337975369133785142) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 1130534362313244752) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 7305649320498383061004) (lf 4764852231)) (node (lf 15637881009) (lf 1135007172595253302) (lf 15637881009) (lf 15637881009)) (node (lf 581699) (lf 7822203200455068467230) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9298167937122211463254) (lf 7315693637) (lf 7315693637))) (node (node (lf 122893) (lf 3473749) (lf 8707745986390446866446) (lf 122893)) (node (lf 8781442908838841073806) (lf 1135039058432458864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 7895990184446622285868) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 16845488142) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 84023517546404981246148614) (lf 711652308504789016) (lf 134150485868566) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 7379562404179991855128) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 116559910174766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107185) (lf 1044931880975925296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080612377) (lf 954849988058832926) (lf 8707800052675719594040) (lf 2080612377)) (node (lf 2056371) (lf 98966515908636) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 112163071557696) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1130538761970434152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205143286557491204) (lf 3408175) (lf 792710508821479436) (lf 9740205143286557491204)) (node (lf 1417261) (lf 1080969474624847936) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 100066161770526) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 936833943771676680) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219401) (lf 3473761) (lf 1044913187466313742) (lf 5436219401)) (node (lf 11879702701) (lf 8855139800492854706200) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 8265006130714777223212) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1130538756333289492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551489900690) (lf 1008895936929988632) (lf 130852890460196) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 116558433779736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 7527136372163099492404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 936856485035114564) (lf 16577880243) (lf 16577880243))) (node (node (lf 6510092313) (lf 864785697394393132) (lf 129755526299716) (lf 6510092313)) (node (lf 12953559221) (lf 8855301932278463594524) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 8855401031261475225664) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186097745982) (lf 8707502788712033533960) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 155659) (lf 1148555360443678910) (lf 6124994647185017716744) (lf 155659)) (node (lf 1368227) (lf 1008900885470511148) (lf 8707908145663846449220) (lf 1368227)) (node (lf 12685058205) (lf 7896107269240841109532) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 9371954901322555981888) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187370117) (lf 3211569) (lf 7674728317161321299980) (lf 110511187370117)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 9371765731446508404766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130533257969762312) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3211625) (lf 82473304375316) (lf 12013707411)) (node (lf 132504104607919) (lf 6641539518842936737816) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510062301325) (lf 109962706092076) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007368015970476) (lf 1130512368188047382) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910037) (lf 1144003925751349272) (lf 101166210285606) (lf 1677910037)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 9298023803242437673012) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 1044942876092203076) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 882780302345797640) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 11677491246) (lf 13959692368) (lf 10847144912193109418018)) (node (lf 8523341855) (lf 7896161312436369653788) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 138552156323916) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3473723) (lf 9396289548) (lf 42334217805837)) (node (lf 130304007577741) (lf 14227767363) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 8265060166213724373022) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 936833944040112140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235091) (lf 3277173) (lf 936830094944108564) (lf 117108257235091)) (node (lf 1482805) (lf 9297933715856727310360) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 8855401020266358947884) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 137999716188196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101165338640532) (lf 10940022812) (lf 8707691961886615994416) (lf 101165338640532)) (node (lf 106115288703129) (lf 7895918118056491204636) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 9371954894725486215220) (lf 680011) (lf 680011)) (node (lf 13798700558169410289718) (lf 1062958374113345606) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 6051171644292049518604) (lf 11074117765)) (node (lf 15637815463) (lf 1080962877555081268) (lf 8781713156148537688168) (lf 15637815463)) (node (lf 8657575993) (lf 7895981169550786134046) (lf 8657575993) (lf 8657575993)) (node (lf 1925315) (lf 131955757547606) (lf 1925315) (lf 1925315))) (node (node (lf 3154370575) (lf 3342663) (lf 96766553096206) (lf 3154370575)) (node (lf 97318524510351) (lf 1080980466318344259) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 9298122870339612098590) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 738675560569667598) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 792716006379618326) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 98966247473176) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 7896071250339426730030) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186161) (lf 1130538757541249062) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 990895282651873420) (lf 819741998096760862) (lf 1044931879163985968) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 7084333436405832597532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 123157516910646) (lf 1663131) (lf 1663131)) (node (lf 135256306679992) (lf 16846258284) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 6789149493632830849036) (lf 10134560903)) (node (lf 1044931881714614408) (lf 918839888039215168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 9371729702649489375262) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 9372026976508780085344) (lf 15906709733) (lf 15906709733))) (node (node (lf 401423) (lf 3490135) (lf 8707800029585975410702) (lf 401423)) (node (lf 35737416622125) (lf 5829873772398985314328) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 7527082324569524437036) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985504407) (lf 810731500307120152) (lf 91270471270436) (lf 100615985504407)) (node (lf 65424633159703) (lf 8855301930079440338968) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 139649654702126) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 1130537658700693552) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509813785) (lf 1080953531370700830) (lf 12349079608) (lf 6509813785)) (node (lf 1548349) (lf 7084369465202851627036) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9371864829330008408128) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 1130537662861443182) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 70927023841393) (lf 90169080578056) (lf 1204357)) (node (lf 10773348927599370608674) (lf 1080971124496269356) (lf 127556637229126) (lf 10773348927599370608674)) (node (lf 16980091037) (lf 7822338307344378200092) (lf 16980091037) (lf 16980091037)) (node (lf 1144037465621446814) (lf 8855355999663247949896) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 1138699) (lf 3424565) (lf 108861046964236) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 963880284506996808) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47833655336967) (lf 7822284265248361283614) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 137997837139976) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 3342697) (lf 96766955749396) (lf 14161436819)) (node (lf 16174817457) (lf 7822131139562495524888) (lf 16174817457) (lf 16174817457)) (node (lf 130305886822541) (lf 9371846803936382615596) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1130533258909286422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410071) (lf 878288799225069596) (lf 108862791794726) (lf 3825410071)) (node (lf 1405158271937331224) (lf 8855446045267516456984) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 999917328870719638) (lf 7822338320538517733428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662517) (lf 1071964473856475204) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8707800026287440527368) (lf 2483101701)) (node (lf 11745419399) (lf 1080959579020197934) (lf 129757942218856) (lf 11745419399)) (node (lf 17114341567) (lf 8265105201110486532124) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 9298113888429124780108) (lf 942187) (lf 942187))) (node (node (lf 95118293049477) (lf 3375425) (lf 1071933685718958092) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 15033983072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 116558836432926) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551800392) (lf 1044920335097200652) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 99516339658901) (lf 3342711) (lf 134150351650836) (lf 99516339658901)) (node (lf 31339638464533) (lf 7084333434206809341976) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 9298239971626505338924) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 882796796832153638) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 1008895937198424092) (lf 8707746005082144538672) (lf 237595)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 7527136373262611120182) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 1130538759688732742) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 8781289767206029213708) (lf 13221798021)) (node (lf 12416589989) (lf 1144013272338382900) (lf 12416589989) (lf 12416589989)) (node (lf 869299194305118384) (lf 9371720695450234617886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603))) (node (node (lf 783713206178758790) (lf 3391821) (lf 792711608333107214) (lf 783713206178758790)) (node (lf 105015240155279) (lf 1008923970718318659) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 9371954882630858309662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 828747553117241358) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 3506559) (lf 108861718052886) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 7084369463003828371480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (node (lf 70926083956785) (lf 882802294390292528) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 86441664369572064459407374) (lf 900806791725080606) (lf 1071953476928258096) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 8264925057125391384604) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8265096208204882935862) (lf 6510321741) (lf 6510321741)) (node (lf 16376463544) (lf 16846340214) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 8707610877302113878028) (lf 11208351879)) (node (lf 3154485291) (lf 13087801408) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 7896017198347805163550) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1130485978969063432) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288440841) (lf 3440987) (lf 936826796409225230) (lf 3288440841)) (node (lf 62126769446959) (lf 6715317487938654404632) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827885064449117683724) (lf 7084369473998944649260) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 792714901499109396) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488019) (lf 918823944382414872) (lf 9002803831672416895012) (lf 100615985488019)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 8855401021365870575662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367650955440) (lf 1130517868027969592) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 237593) (lf 1134993975838007326) (lf 1071957874974769208) (lf 237593)) (node (lf 8389140541) (lf 9297978754052024352796) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 131954281152576) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054572732) (lf 1130538762775740532) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204359) (lf 70927023743041) (lf 747672313524437000) (lf 1204359)) (node (lf 11611185285) (lf 1144008874291871788) (lf 135253218738246) (lf 11611185285)) (node (lf 4362592303) (lf 9298077833243826683932) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 139651399532616) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624254603) (lf 3473719) (lf 8707800028486463782924) (lf 13624254603)) (node (lf 97318390292621) (lf 13690830915) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023044231) (lf 9298023791147809767454) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 3244399) (lf 101165002326036) (lf 46731190542357)) (node (lf 3557187603) (lf 9297870665461944008728) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 9298077842039919706156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 792723704772952100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759285257) (lf 878297595318222876) (lf 129753513033766) (lf 31337759285257)) (node (lf 12416639157) (lf 9372080980121890029592) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 123157382692916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 107762542444612) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 129751499767816) (lf 2483200005)) (node (lf 100617059360903) (lf 1144009973803499566) (lf 130857722298476) (lf 100617059360903)) (node (lf 12819226783) (lf 9298167905236374257692) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 8855446073854818779212) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3547567) (lf 82472901722126) (lf 774704907278172292)) (node (lf 1433647) (lf 16912769148) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 138549069316126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 1130533258238197772) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136316053) (lf 3375485) (lf 1062930884510711828) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 9371756733043346669614) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202601) (lf 1130517866820010022) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269907) (lf 1080971123422527516) (lf 8707800048277673082928) (lf 1269907)) (node (lf 1515673) (lf 7527046286976412385308) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 9371810780636921724982) (lf 1827027) (lf 1827027)) (node (lf 16577781943) (lf 16846028880) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 7674521151578461880332) (lf 2617319431)) (node (lf 15637880997) (lf 12214362166) (lf 15637880997) (lf 15637880997)) (node (lf 106115624272048) (lf 7379481342685233922078) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852597349) (lf 139654889193596) (lf 7852597349) (lf 7852597349))) (node (node (lf 95668115988614) (lf 3375445) (lf 828740405352136718) (lf 95668115988614)) (node (lf 131403384938639) (lf 1135030262339436640) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 7084333445201925619756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930605) (lf 1130512367651176462) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371463) (lf 702645109250031640) (lf 127553416003606) (lf 47830836371463)) (node (lf 9002857885867424645268) (lf 8264961083723387158552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 112161863598126) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279994892218925104) (lf 936845489918836784) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 999903581552459926) (lf 10940039198) (lf 891813889879621688) (lf 999903581552459926)) (node (lf 1564827) (lf 6715425576528734748700) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 9371954895824997842998) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 1130533264412213352) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 7674638245168773726220) (lf 13356032135)) (node (lf 11745452171) (lf 1008911876090232867) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 9371756724247253647390) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 882790748243132424) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436219405) (lf 3375457) (lf 9530507278) (lf 5436219405)) (node (lf 7583703085) (lf 85772107743256) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 7527136367765052981292) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 10403086356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 13087473688) (lf 114360215797796) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 7896125281440327368728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 9298239972726016966702) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1130538758749208632) (lf 16443662547) (lf 16443662547))) (node (node (lf 6510092317) (lf 783720904101576748) (lf 8707800059272789360708) (lf 6510092317)) (node (lf 4094009373) (lf 7822284264148849655836) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 8855392024062220468288) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 8707493781512778776584) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1335435) (lf 70926889394241) (lf 7674674271766769500168) (lf 1335435)) (node (lf 99517413499013) (lf 864786796906020910) (lf 129756331606096) (lf 99517413499013)) (node (lf 4228309023) (lf 123155772080156) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 9372026963314640552008) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3211577) (lf 936825696897597452) (lf 1155085)) (node (lf 97318390243469) (lf 1080976073842098252) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 9371846796239801221150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 828747552983023628) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371656237074) (lf 3408241) (lf 108861583835156) (lf 83418980840616371656237074)) (node (lf 16308936883) (lf 7379472332187444281368) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 138550008840236) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 16845668388) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462601) (lf 864776894858919964) (lf 8707908129171172032550) (lf 101715094462601)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 8265105214304626065460) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 13288128539) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 9127854088) (lf 10000343173)) (node (lf 12416508069) (lf 918833285130903604) (lf 135255903092846) (lf 12416508069)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 123159530176596) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 91268994875406) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 17047249022) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 8855392005370522796062) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974505) (lf 1107970729880502284) (lf 1974505) (lf 1974505))) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 7305658333195195957270) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 6715425574329711493144) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 7822239238048180518958) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084186217) (lf 1130533259983028262) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85837127663780156267462668) (lf 1144021518205829148) (lf 130853695766576) (lf 85837127663780156267462668)) (node (lf 516147) (lf 8855211860285916020764) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 9298059833138968330294) (lf 1728715) (lf 1728715)) (node (lf 16577896633) (lf 1130538760359821392) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 7674584201973245181964) (lf 2617434119)) (node (lf 15637815433) (lf 1144014371850010678) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 7895990176750040891422) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 9298239994716249522262) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288457229) (lf 3539285) (lf 882783600880680974) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 1135039060579942512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 8264925065921484406828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1062934733740933134) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87421443301523) (lf 878288798956634136) (lf 10067378198) (lf 87421443301523)) (node (lf 65424767508519) (lf 7527136356769936703512) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 117659421818926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 1130531061630828592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253981) (lf 963857187447791646) (lf 936849886153408568) (lf 253981)) (node (lf 1400987) (lf 7896017197248293535772) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 7822338327135587500096) (lf 8389369885) (lf 8389369885)) (node (lf 70926889558125) (lf 1071986464089030764) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10268778631) (lf 3440943) (lf 7305739392490930634764) (lf 10268778631)) (node (lf 24741897609229) (lf 1080969471201927232) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 7822239229252087496734) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 10402988040) (lf 7986815079) (lf 7986815079))) (node (node (lf 663601) (lf 3490145) (lf 8781713106670514438158) (lf 663601)) (node (lf 106114751783085) (lf 9297861658262689251352) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 8855301941074556616748) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 738675561106538518) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 1008889885857701912) (lf 134151425392676) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 117657945423896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 105565196386356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16309182643) (lf 936856482887630916) (lf 16309182643) (lf 16309182643))) (node (node (lf 794689) (lf 918828892922937388) (lf 130855037943876) (lf 794689)) (node (lf 12953559213) (lf 9298023790048298139676) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 9298122889031309770816) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 8781289765007005958152) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p32002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb29dbd3b703fe07ec4b553b794f207e44be462387aa0f341ef8273270a09c431187f11612493408293b581a6074a9d9c4c90c42132c044808b25761fc4927840b27561f129c3c1b30816071c055924d004e4e1c08283e50b76075a9d4d32b2751188e1e683d506121152310c6230b5a18829d8c95111570f1c45b88aaa75f0da44a58895926222529d6c2f10232444a2a8c4630c6e154424485ed025615ba9d5c4630cea12242f6856924994ea69d48afb03be2c4a9d4c1e303de2ea29d3c67908c6493c24493a70bda49329d3c4630cf24bfc095848896134e9c9d481ff03d62c229d4d3a7162607a45b253a783c607ec0fc8c92a74b034c0ec4491920a4d6424853a396be14945b253a183f607e46fa8d830f0a38129cfc5b50b5a0acc1ea9385268e075c08281c0a73b17b42f087f0a73706cc0e353998766113a9cbc42b0e494e569c793910fe31fc49c9c1ff03f607d457853918c0e186a9c7d38f03f207a40f98ae6a71f4e3c57881df16114e3e0f181ef17414e3604980b8a71706e40d980b8924b24d44925389812603429c3c0ab249a041c0135385841209cc013538386be08aa9c0c42b089d4dfe00c8650a6fb1a349bdc45d09214de622e80630925249e48c8926a6ef0c6c1f25375840e1a6c32853738e5220d2444c92b11114dc6355822926df1ca44824885926622129b6c017003a03429b5c55926d324f446dc93111b54d9e61581df197d49763e8925ca6cb19443ec877b0b914d8e61a81df19954d861e388af128e228a9afc41708954d762e887e088e7116c239535b90b24d6649988c0a6af080410847e38fa21f8a9aac06701194d4e07680fb01f241da882c193031a0664882535185b21c9a3f0c7d10fc14d363ec934ca69f116c32c84b108e54d363bb85c8806f0cbc32d803704254d2e1c6934990ca24cc44e534784e2026406753458f3a1fba9a1c10502814d06306843b101502f605e800d018149c62199270a67f1af42998770a67b10bc99dc7d70f52202299cc3f90db61f9a99bc1b503ad166e302932e89e709c417f82de89df13bc2cd84f2a66b173430b53338bb64cc636a925ca65f1f5c217880aa65b2bf40f18baaa65707ec734c1f503d62b9a733ce671c0e380c4078e049ccf39a473388131cc939a640b881d1cd14ca65c78b91103a2d923f8c7f115f607cc5b247f183de07e45fd44598bde1fc20a4c7d50fde1fc43ba866f0ca1050e0a1800f0291115e22c83c908ad4c9e0268482904f153c01280170b22163c34e849c904b00244138824a64b025c27b80ba894301d425053238fae1ea440485b70f014c8692a88f6a5470bfc951531f82fe024c0e944a188ca162c34e84a0a63b10e4406531b8cd6120298cc73b0cfa1aba98bc65b04214c5621a88068acb1d8406b45618ac215942e453138cfa1cdc35753118f4e18a4356530f86360de2986c04d02894c2e979889ea61310242068220a60f24cc482530584fa0c42981c10502fd20363eb880ca603242c450c91911414bfe2318205009e009a97ec5010eca14f297dc5470b9112f625e8862a5f319c42858488a5ef3b9477185c8a5eb19e40278484a5e724d442d52f18982218e34992ec905720ac431409d83720272977c46509354bb6232849ca5d71a8416d52e388ca4b8a974c217004d4b9e2018c0aa5cb1f5c11d869b0d3e2032971c6a109394b86103823aa5bf04140bc52dd8a62186a426c5e710994b6e13882fd05bd4b6620581c4827704ec96bc12b004d4b560938135004d07162f681c4a5a717a42b652d182160f92967c69d259b119425052cb88ca1a8425052c183664b02964c2070d4208ea41ec92b10794b1e2018454a57f06cc95f48439232210a489c92b1225224e2f285e7182d20ce4198892a58b1f543f848bb926a22ea961c8f711c3251c47048e7927621ca472d25b11f120b641688e49133239c4808898a56706cc95952c18be24afe20081c6917b22f447a8860a49f17c492752bd82d206aa959c5f325654aee1d992b98d861f32403c7d7100d4ade45d8935120d4ad60da81b901a14ace20781c6a5631b1c38152af86064a82490c9210ea54ab6447893112794aae13882daa55318fc3228722928b18cc31a8722906320c44a04921928a251c48e482f905e2482943c3f7250d4a9e0ef8c9aa54b495449b52a387fe113a950c3b1089d4a7e1d39250a53b02c40e3529b8412082c1f2529984e20ac245cc865126622e294bc3cd05b549d63e89274a4ef105493b48499276212294ad28108954a4e10a840505554a4606681d8a51f04340eb488d92762232946c46708d21722945c5450af94a2636b8290a50f177c36b87e6a50b0c6c941c271080a0f92940d25b116149fe203927d825e493293dc1f903e62bca93cc1c70386101c0a25277862a0da293ac5df0fc949ce09b81aca4e306d40b381d6a4df19d4243472b90b21ca6499886481af1ca431e872a81ab035400a80d6a4db254422588b5906622d2935c39f24d301fc933c16b035522064918880a4cb0b1448e887b928e21ea931c105004d49860da81d8a4bf151c2b7525d8ea61f9c48f925b927624e292cc06501a121464a38850a4af253c42bc90110ad49564a38944a4a70f2c1bc525187fa113a927c1b3016a213620581c6906320c442641c5836604c40e2524d83660712925c08b0359) (ReplayFast.packedGroup 6 0x4f9602a815d000601f29ebc36727ad4f8e456890f0d511a26344857709254f869808059121a20e603e837f91ea20e21bec37d07a60dfa9efc03d276900de1008036a7af080c9eb53dd84060d7c115936f0d5d20fe495883ea7b7003c0058178a7b3002c0bd5373840608a49b9807ca7af1a0c02f822a8933119424c53d58406040c0c5835d045605749e9c86b108b246442253d180e212721abc7b10f6605f21a9c35707960d4a9e7c5e10c06186a9e6c1690c1616429e5c1310bda15ba672d3c91b0e0fe467253c987de0fa41f58cec830316cc2d68435101105f60c0801702f94c563d99314a78f041409f53c58a6e18829e1c5e10c351c2e00e80ad24f11c1e38586350e0d4ef63e885db014a4ce436d8291276724fc43bc92310ed4e1e5c1852716e54c0634086aca2a709bc16240c1a70e022c060915326014c7e33c8220a603022c9d6518d8ac617228a9c40122a524e6137870f058a24e449d887ca2a7454c57b81f51701454e0f781fb183d453604980b683b30f3c1e4860703b108ee2198437047503062648621018145068a0896b03d2256a8a0c1e303f2272289dc491169f078c286c1f9191912465b0847b83d22c320ebc43106ed071e082817a825718cc31a8724818304ac25f84cb0992118c041808901164ef412d8251048a071c0eb80c1016e1fc49d4847b09f6143c00f81b901260254181842d061e074c0ec85bb0c1618341f2931f01ae0dcc19186d10d4619420ebc1c708c606cc9808491060610dc9db81d7276606cc2318093058e02ec01383e50a1a041c9264491838e128c9dc81b308c64f0c9e2850d015a49342488311085a074c0ec81050b764a6c013449183660c3c9db8027020a074c21993c723b212440c78b4f06ba4642248d13b22a645048a6865b231a018c22e8490969f2d5c0ff8b4ea78f03a49e390b72746063c0ff8b60a78f03a486953c5a78a0c3c9d653c58176007c0d98463062210b49d9c1d903ae16b49d953c383661cbc188842d03b216b42dd93b2a783205458c533183d62c12980d08d25f307ec0f58b0ca11b42345c04e238a5e149c711508d83c632ca83fd221243a1cc490f41c7894641fc9d481b3038d41fe25181b5038e1fc4833c42d08a5415e980839090e70294609485ba66221ca0e3c4630382071c2f685f125f24eac244865310b603d48509057210641fc833874108ba1a04031849189221ac282bc0f520ae41bc848906b8d06018c356905f920a24cc460937aa0af1d04830906d211e0804341806308ba1ac4482893310ca2304115849306b20d742ba930320b1216e90e918d0d5a241449988651182216c82f908d210241ac100845d00c608ac249835906ba15d4981905690b7216c90f518d8d021a0c8c6485b920e24d442d93c084230804019828904214f0691191d9232245dc19882030512083a9dfc10502894ef6045862327594eee0fc8b80a773024c06953b5812602ea9d9c1b503a60764305929b08c64934082802702fe02b404a83a127560f941b987caa75b4e9c9d1d3a31701075e0d985b30b7649340eb81d9020a024c01353a783fe4e960fd8b60a74707e46f6531f816e4ea400e81b9263d4e8694d83e50efa0c929cfc5bb07c90d5659181e3189104ae095830907fe0d549a3c42d27314cc649d8948a51f07d457e44f3836a4a3c2e44355a70e04ac1ff83090112022c9d4835509e52d7e5af8b8f03d62c525afc1e303f6332a279d24f0366118c0e081c70ace4be4244867905690d56044812b07fe022c9c393a9249e4eac1aa84cb01062d7c05584f30612020c9a39331019d13ce1ff830909e60ecc3e5844f04ca10a49cec207272b1a7c11d538789921882998c42b2546092416d532da65a07bc57e81df162913ce21584f2a5af07bc5fa52d183e62bda095c4c90c4204aa2a8c0d304e6024c159412b897e132c23180830112022c3f88b090366493c205812b0b5a4e7497c84890cf21544159939f07aa07622a8c08908c6022c3f8924f0106132c25f812b273a122433c92f90b5a102c0d98b090156154415683d504e24e922a8c46301164edc04180890fe202ac01384cb097e04ac927939d091218cc31b85ad08164eac0d98b0905fa034c0ec81d5086610ec0b892d082571fc4205924f275606cc9db8b0908c6071c92680ab004e154409581050212122431992d703ae163c219843b25a14b5e3f8840b249a4edc0d981c70156009c0828b0925ae0f5413893b4a5af1fc4584860b0c1a4edc9c3843325a31eec3e243558992118c041808901160d54324863526624b443f881b3249e102c24485ed038e493405592d6a5a3118c968861b272a16f4927840b109a02ac92692d709114b4623192d0a6630d5436386cf06120ffc156825508ad4b462f085e309112d7e05593a686ab132c26480830112022c9d983550ee30c24311c3b308ad0d56310870d08c61fc458493b70366493c20593ab25a20f6c1ea8273270a09c431193a70b5a172c9ce85f303b2075c97c939f020a0a5c1aa877116be4cc40fc8b8f16f22e4499485270daa48aa998cb651b0635247018df527424eb25afc1ff03f62d7c5b493a3165e2d045b387d107ea0bc440d9330a5a3102c92781b30d2e118c9dc85ad0b664e7497c84890cf20acc15680ab05fa0c2c013872510064b440eb53b98d2e118c9c38803086e)) (q (ReplayFast.packedGroup 6 0xf5415844c580d6131215ac35d056952360978407291717c4926548985a2034aa2fc729290e4fdc00e945e90df1a3403182bb10dd521e3468063290b1ca4a058228a9070b5c34dc69b25c1417e340905ea9031e2c328547f8736113a14dc29b28e71b2ca39547d90ee2292a3dc31b069951e613c86508d4f241c35354778ad21222a3ac63d0e0151ce04a827aa8e315ac0a2546f886a0f92a36d2a90f7551ae2f287ea86d70dac0bf540980be5022a34c42b08a5519e2f0856ca8cb10eca31c60d24c1518632c86aca8bf0d640bf545d8cae1ab2a2dc74d0c4919863308474a8b3010ca2bc66b09095156200924ca8a710b40e953f386ba4fcaa28c3210221513e2f881c28d6317a42b685bf0a291abe1d1837c8c4b1ac431286aea89b181c0ea544b8ad249baa22c06b25dd50e630681daa85f137404e5371a6e245daa12d4250cb200e448388bb08e950a602d9428a8571a0c11454258cb21aaa9f9d37d27e64fda929d25308a11dd63e787750f99231e02e88c690df21bc9be54178cae1ac29f0c67109094f763039260a77b45dc07490baa6e7179c0e148c7a6fa1a3415c886f918e21bc1145371a2ea12948b946a18d42127a9a2c693093d4ce6946942e82b71a0c0ad53338d064f7298bc05726e54b9625793e0a53b1f449995279836649e2948c68326e14a2632a9424a50f1a0ca1552778d0650e2495c0571255254e1fc93bc928f081c972493b87f24a22498c463288915ce1af85728c57017c315468988ba1a22496c063282d248e100931692331f4499c49038faa4d12480c5f125391fa63e887e8841f080410742138402084a0dfc1af037d11de22d847691ff0e0c93b41cf8362073a112c2030449124e22e84928453080c11442278406089a47ac43725211fe63e987f88fff1f4c3ff47fb8fa61fea45bc7d1250d1f963e887e48fcf1f443f347fd8fa61ff244dc8b71135213e45b884e9153240445448f3920223fa46ac90111a9002647a8008918b23d446248d39246234a465c9231195223e498888e914f24ec4534829927620a2467c93b119d23ae4a388ea91e324644a948ef923224b2318c9030c6116ae47785aa91db23c42d548eb91d616aa454c8f30b55229e47685aa878f22a41e348a5914e0f1a414c8a5078d00264148008a82706cca0954498d321262a03c05d280d511e2f39390a7ef018c9fb53d188ca4f4211dc20704754c7e102931e8423197c108537d80c64df222cc7d508b14c9e2319326a54710ac9515309840a4c2298dc463263521360d9884c9127178c4494111836e04423c0c7d90f0109ee104827a900b1f5c40248098fae2022405c7d71015137e23384de838306cc0e041c38366070a0e4c1b30391088610282208907118c241448988c61222368c7db0da11fbe3ea87ee8fdb1f543f647eb8faa1faa24fc465093d0c9610583248aa711a42a941d5836a07520edc1b503b5074e0da81d28fe71f543f9527587f649d2242c463090912062318480a8471a74a11429984120a629a0c7d726814b2603b92c8a5eb118c97a54458a061212a21c15f004d510639787228c4f1aa43138712a86f1dd43dd42b58cb208ae3418203286e08aa157c2af079a0ad224dc4650aea126a983c06b250b1a6497648c38d8e1c02460c8c326f50b3e34082cf260e4c021a0c671068122b6218928490df22b443748658b5e1632167c20308ba2194460822b09260d642ba817e858f0b3c163537184060aec39d9370a87f05fc00e80d2a63b182498e543d887e0e42a1dc6970d8e194282bd0570d5150e69c19437a6de1ab2a1ac00d01a51c2e2f8870aa86723e446cc93b11b150c61038268a85f4d342e4810d0aa54b2e03b92caa31b04242e445678ace463223ac45b08e950b6101822aa813080c341940885331b2c14c53958d024dea988c69727f924be039820706ea4e52487c683040608ac43788ad121e24bc988542b8e961aba2cac2030b2950a634193f4a84f196433e873b0d5550963a186aa8b03161c2c0542388ca01d42c5849ea7ab017c9ea54218bd215ba49ac693093b1194035849c8ae7015c3458572922324d4488534b888e37b2495c35f26964e0a48bc92b122d507e00e80d892371c4c43788ad1235228e4a388a3078d50762178454a8370b241f253f584064fd2a0cc6450e4d505e1ae93f6a82b00fc04649338d860232262c4650d26131424e4573a7061dcc3d3893310dd15c62b885af0ae5121e2318486a82717b40e154118c6a1c9a442c88510c9503e1e682d88c5718ac312940986ba08aa1a0c46300925022163c2c707c90cee1a0833b07c920ee02c883b00f94e0e101938282bb1b1436f410382060572a06c6410c86009aa05c2b701a54fce9f988c4a813143c24245818b021722a03c68526f50a661638299013209eaa02c7a90ca124ce456892e925324cc49454038406015c9c1c68b270550063638704a7ff116c0188474907720ec45688c726f94ff63638726a607067498153fb84f20f929fcc2030d160d9c11553f784061a3411553f5857208a29f1c2b701b14f4e21d860d266d0a8e9f1886e852f0a8c14b83e4918722ec461415b8406063c1ae815b27a608aa9f9c8f510d94fc62dc8512a7df191439253ed8caa1ab29f5d3591209165615d82288b27164c2db8594a7d301dc97153e78a8e1642937c46324dd) (ReplayFast.packedGroup 6 0x55ec68643c787620f1cabd888a914b09bc17489529117222c0f58e1a91170ec4abd8d8d07fa077caa68c08878f35e41f883b10362115c172830f060635540ef80c7084609bc6048401038a179ca72959d20163864926809f1c3e36f408987d30c020c54a6788a3078e2294369888b10ae220497381cf058238741ae8e178f0a0ce26dfc3b12af535e60f583b12af6386a1b2cc9b06ca35e26ddc42b255d35e60f58e1086cb1cbc1b28cd9aa8e1884603c5e30a75224e20185e52a7a1fba1b2ce1716da0d94214957711252fa6201900a86cb326c213952d16da33641b281df05ee2fa420081c50bce53949268dbb013e044c0978d7907e2301c6df92e70da654e42158d3b04de1c3c70ac0c71aa755cc162887b10e1301e1f886d7101e175c3c287e7127a24fc4478877127655cc1e18d3b067210ac1c08d5286cb326c1b2870f03be2db46a8959f1809224e9538c0486cb54b464d8b6d19b20d946038893101e077caa78e152b424b9aaa7c5e72a9d5686397951d0c4214249598c04a5cf100c962489399b2302c300842703be03a449086d30dae1b6444995a108024b9aad0d2c51c29354e181844e98170b94a8f4c0783be495c30084271816252442987ff039e1e840a58cf11aa6301cacfc42b2aef1004a9c4cf18c0633c26c5c5af0c39302e92d8d8b0c0618742e585e70bc617946058c03101e24626c5d2571aa6301c687c4011a1310acabb43659936180421387d32a5a2db466c81b105d609bc6848d0f24ae0b1443e88831102077c42b894d180e073c3ff84010bce49341b2812f10520fc46c54d0f818e326a684c26f05d6031c3018601084e0b14441888110ae25340e787ff02961e84678c61d0b5e164266cc1df176a10042f3959d1a1e402ca9c8cf108563364063870f24ae53e468452578c02109c3d19256ab3b179caa3559b87fa0e9c22946f18de224f2accc4270c021ff2acbc42f08a5565609781c0ab271b54ac8c523124153d63dd87cc87ef0fdca7a8785109e250cab853ef8c7e4fbaac7c5db0fcd563613794ceab170baca91558987fa114a92bc1590ffe495c0e75587914621c414655858752114a5b6cb6d1935560e41881beab031784a7c557f89e2168c30b557d845a0b6aabdc30f08ad55e633b86730fe555de1818454aaeb10ac1838454aae709bc1758290aae31b6c2ed87e8aadf103c962556d8bb62462ab3c40f03890efe1f595671162112c1e083bf05220ce44478874aacf239c4469566a55b1e14956556b8cee1f2aab4c6bf04d9559e14883c30671500633794008de3236c2ae4237846e075a372c6f10dca1942ab2c41b0ff551fe214947eaac70fd43c287e4aa5b54b464d551592421d4c2d19515123d55861ff95352a3d557e387929caabb085418e834caab70c34a0e552daa5a07a46ec5543881a550aaacc2150699555e38787fcaaab16e428b55538ce2121aaa8d2950fc9553e2f28c0aaa9b179c93e554b8bca1fbaa76d4ed09d5552609b856eaa8b179caa255478c0a1872aa2c84d249a01140558123004d4ab61fa92ad0fc9550e2f29518aa8319d4242461b8c0a186aa9fc54b022154f6217860508a61efc404553b876201fc0d55539876a114aa9bc42f07fe1154a9ad2b30be60a9c9625533825e0d42a80c3ff05fe5402a98c5470b1d54be186951eaa5b2db4a95c3b52a530c2422b55278bca53e2a92c13706a1548e3878920aa4301fc13654eb8c6e53aaa8fc3b508ad547629d8620aa37149c94e48979102225a5b6c1e316d9546637a92c4aa2f25044798616a5bf01d496f492192421ff2a8ac8cf09e151b634b946caa27181c93853b18fa61e8c18a93b0aa2310a41ce8452aa1f1a7424c52ada55a0ce2a86c3d5055904f609e924caa171b6c61c55098752115aa83c7950fdd541646d8558aa071e4c3f753b1a7621ffaa80c42b08a953fe21582dea9fb179ca2a54fb8f461feaa7cc6030c3953dea5c84eaa9eb0fc42ea80a729e7046c0df54f18bc21872a77c69d093953b646a8940a7c301349f054eb8c8a1c02928c42907264942a74c22d05b1539e36d90aca9cb179c95f513f8bce4e6a809c07525dd402e214839b08a5401e89f900b00c60184803500ba27e404c02f900aa27f015402b8059227d071e0cd81c6a61752cc198930aa4c701b493154e38d1a08a2a70c1070649520e0379482a83f01b4a0f8182a9bf0b5c06954dd862a1074a6dc2c511022292a6cc6051011198603892848aaf155c33054d780624b92a6ac37f121a534e34186aca9a315d424c54cf914621c414854198c7e5062a5fc679297d533630592608ef31de419254cb808a118c2b48027091202b40a354c9888a0e42a63c8e30af153160248482a987196ca5346cf8cf2013c244427b8d9e09eaa60c03100f952fe0278486a97b12ec49854bb8cd6131c498544b809a512a498c049126152e646988ec8b2b1a1c2ca44bd80ee12f2a59c331296552de03a8862a96b199423954ab8d2652aaa59c663042552c626d86d0a95f0c6c1bd530ba6160e32a56c06d290d52ae26093d0a86b50d404654a9894a231aa53c03305064d5aa52c039065e084aa51c05f06ba50b2a50c8db0b550e2e222838aa93f0614a4ec4430721526e2d68590a93318cc9765497826e497aa4ac16302211a9e97986a6a92716dc30d5491865e00dc9858390a91f))) (q (q (ReplayFast.packedGroup 6 0x3a9c7ac80f71d4e3d640758e909dbf0f7c1eb8ede9d4f3a9c0798f589e47129c1b24f19a56a0b6275dc3cf0b6a3aec1314eff8f161fba77bc78b0f013b7e16d8e969d7f00ac0188ea09d771f0c3f74eb9809656c275ace7f1cfb3e0c2548fa09cef39dc25a84b71ef939de73e84b11ced03661ef83d7037206d406c92eb27a1014e0298eda932b3d644ca8e7e9d574b8c1334e9f809a4f1a74cc6c726e93a4e102820704c93a16231846509a539b64b080a112a934163388a20976b196432d8f4f009e3c5a51ac67f0d5928862808484940706dc0dc940c918b18f438440a7814e231474e8a0314423d3a511c7310d5128860218a209407231474e8f61014e280c1448f1700822882501c5b50b8e11ac28c88c51d3a3d8427480a7079e0f7c1588a03144303b47394a0383662edc01f81bd1de123164628eb501be280a50ccbb501463412501d2b51dbd231605383cf07be0ac44628a02942b4ad476248c58b6a010c01f85c70a323aac1438a1509d2231477b4a1580863e0a501ca031d564ad406f8e6c918b06cc4624a0589461892501c0ef2b7127fe7d084ad1f69265e0dc81b505ae0362443d2f3110d0dbe0db81b5030a065c0c48f191dfe0dbc0bc499581de3aaa081c0550312040a462c1bd176d1a9e48d8228814f0f3c1ef82b10b8e06dc1eb85b503721a9c4628205041a4bfc51a80270a32119450180a7050e3a4c75c8ea11d463a64adf82db0e6a0aec7578a3104b21b0473584a91441029e2da85c70a320f7c0d983d71d6a3f7cae082db1e7a0aec51180a7132d231635383cf07be0ac40db85bd07ae16d40dc8e85118a3c8c4ff8a0505b6081c01389951d3e3ae439a8a0f24123abc761880b258a286450a87f70fbe3afc3de8eba9d3f06cc74f49959e4606cc4ca80a31d69281679195bd037206d406c81b703723e2c1038a049e473c8cadd8eb4918b3a1435383cf07be0ac42e381b707ae16d40dc851908c6009c10382db1d2e3e2cade8f23118a3ad2791c283050e3c8a7c5cf8b057a0ae47a04f8b8b8e16f42da85c31d920aec97b4e97837206d406c4e858d4e0f3c1ef82b10b8e06dc1eb85b5037206d47b08e9d1eca3c5c74b82890a32118c013820705b63ca4ade82bf01b23b32353c3cf07be0ac42e381b70b6a06e43538f611d3a28d478b82891d2e3a1428c4e979e2e0a240db81b913fe139c2748f571e9e118c01382070c76121426484c704cd28d674e8f61079e0f7c15885c7036e06cc2da81b9040a4bfc01385191e9e13a450080a11349231674c8e911d2e0ae414295bc8d4f23141e783df05621a9c0db81b914060a141438e97040a009c14381b9036e0a1474b92ff0b6a171c28c8e9907be0f5c95a82d91d2228d415c86db144528d674c83df079e0f5c2da82d91d220ae49628a3494070f3c1ef82b1140527fe0db81b913fe28040134a03836e06e45018a05940a009a742c4631406009a462c3cf07be0ac40db81b91d6a231401382051e460a0c50148c5879e0f7c15886a71e7a3ad40dc81b508c611947c58fa7006a1a3403188c51e460a0c33293571f2e2162462c8c51faa09647424f978e524fd47cb48c59e7a11947d380630d1a118c7c584a727c623149bd53e380c61a340dc81b510da50a47cbc22927c63b7a353c5c7036e16d40dc8207004e118c28c86a71d6a3e5c79195c184823a160778e849f2f06cc14195c08d4f16d42e384630a32119474982850cbe28047cb8ea11d4600ecae28eaf0e861a0425386a7124557162da85c708c614641428a011f2e3a842718ea70ebe283c3a38ec29f2f0a14231803309d2139c7be95c51f0e1d7c50787471f2d5716142846508c63de432f87430d02248c97995c3920e1aa2749c46508c606cc74982872b83280474fc0a313293a4e0db81b31d423a8c74b865d047e09041218e9f1cd63abc01884b500b21d0c34086ab120e243445d837f08ea01f42aa8185032e050474952099d6a3ae490495bf9d723ad432a83cf07be0ac474e81b707ae06e474c82db057656f41428e97040a4bfc0138ea108ca3a8c03184a7252156f60db81b913f227dc01352098cfa195439781b70372081c013846308ca3a8475184a70d5624149ac9208ab770a1474b55b9837206d407180d11d2148262328ea3094e501c95a8e90920717ac20489028ddf07fc90446e38dc61bbc32855b788d211942c7554f881e17ccaa792c50f1656baadac209040e0b62ad9d2b3008a2db20bac17102ea009aad8c34b282556be37686e10ca105de219860b02ee4cdaad6c5f70bf23802ad5c43302ce074aad4c60b02d20752ad3c60b02d24cdaad2c43302e6074aad1c6f30a310a4e2df85b90b210a3e14983bb051d48260fa81eb1741410e25984b1208547e68fc9027096e4822ad0c5ed0f26553a9b4c5d70f0a1fa49b485450ab92db62f98b6cab2b04bc1a9556f8be6553e20787eeaa9b19bc381953d8c8a1e7aa96c5f32add504e33b82209a1b17cc68652af88720b863d8860910110b7617083d505b94a9e09894129937101caca49198b9e545c48c436586ca326c6ec4e1f845a0df270ec71d1af1386e098856c993707a464d4e1982da06aa6c6c6051af310e44054d558bce49fa686c12f16d930262f2861a96db103c9264953881e4acc2848458911710bcacd43c78bca4b121b2d52d19362db41b283b1078e) (ReplayFast.packedGroup 6 0x138445c8f3d105621847908f8708e719942394053917a4e2c7e281b9036602dc375827d1172014c794805100d601a40328f3d0eb2170c41543cf917a3f140dc81b3016e09f41a08f29049a12741e78051106a01942e18f58879f3f1445e8f29037209840db88bf079e009a1ebc183034d0f3e1e783d708a2268245fc3cf0b7a0f5c2da861908a23d8475748bd801600f405348b9836606e415480b690df3de479788c71da521860d981b90172138405b827d10c2196423992b50495218695a869488e700ec239482b9e2e3d3c01d882a8b87170c7e281b3037202dc15488608b87171c2de85b50b863d047c78fbb1f5652a497b486184961a5405f88590e5216544ca80eb1d911a567be80eb1da5092e8bb80eb1d8d02fe01d866526ad014e0d981b9016e1bdc05c402f9f8a014c125802f017e39f434a89fe817f03641258f591f8a03f40718f291db201c495a402f849600bc50a80d8805f00bc7ac80bf01fa3e6a3acc3df07ae4d4205fc0bf256a22f47ac40bf9eb201c445e402f81b23f14029824b0eb221840178f5910de3f14029824b0eb221842458079036606e40da82a9017e143c4604861805e00c40d981b90d2a3afc78d850925c51d661258fc501b23ca43ac8f590496218445e8207091601e40db81b900de009c23184d1151921861ef83d7036a0b6c06a88bc8eb303647ac8fc500a6199c363875910c21c043818509055221bc7e285090d1e1d643638727056e22e416b88bd81fa3bc245ccfc50a12138402c80fd1e6a4dd4a7188b9296921be07e917690c33f1406c824b036606e405c86ff016d20e600d937e906b006400d86670d8e1d6434786510e4616f41eb933a90573f140d981b9017202dc270827d05523c5c332847388e622f49ab4695898e3412125cf590016029c02380490052014c415886f0d2a22fc4cb824b176a01644308e77032e3b6c03e8839106a4d647924e778016029c0228ec490c3038c767483986de065c41c8860976b038c76a49978016029c0da9388918313441b248bf8016029c0248e7c8d2b014c43786950016029c7e286670d8e1d64460486f90de002c0538fc500a6199c4cb800b1dbe038c764486f8016029c024882b1cfa088c0238fc500a6199c03c886f0d8e1d6475d88be932f1b1c3ac868f118322fc363801100260f3c2da872302923f7a437c22300163b7c0718ed510de3b8a45fc70101661c0a415c05300164bc407e8fb486df1994a52405380f23f1406c805309460d047e084af096a39dc7bc8a150016011c755405380a603e47ae405381b201e47e281b3037220ac23288bf00a600a4018802f005a3a449ba8ef5017e3b34154917680a722fc41580d900a623041b78bb511821194748899700923c621b7c0d9105622fc02988c108ca0dbc74880491ea50dbe06c882b117e014c4608fc5036e06e47a992ff1d9a45dc7dd8f571e6a196c1b74f53a56a3c667a78edb81c63b4a766c671297923067e2937500164e2a029c8bf105603647e28053001601c47948f5280a7014c45f882b11822ed67668bb5256a3bc25dacfc507be0f5c5da4ecd9f8a0f7c1eb8f57176b3c647b448c180a6196445f80d900f223047ab8a15008e099a50acf291f89230695a80e31d9223041b7c0572521014e415846501b201dc748804506de038c0298a1486df01dc95a80e11d99014e76d84651d22011c03b865901c623045da867d0e76241c486942525e60dfc1b7807d256a014a76dc077132e3b6a7a9cf571de3038c76c4edb9db6038c7ac4ec59de2038c7624bb5a56a2304a138ecc9183171c2de85b50b864ad497b436f86de046410948bf917e0364024851b00f206d426b8364917f22fc06c8f531f8a06cc0dc80fd016e230445e8bb49ea720ac2328e9101b201e47e281b3037202fc1548266917f03647e280fd117d3bd678d8ef50ce60aa4110834304d520ae06c80f910563d4a5dac4e10a12143c7ab934f1e9d23067e2827d0552248c78b48bf836606e4975482b80b23f140d981b925d63f140d981b9118202e479480b709c2143c7ab827d05523d3c9a78f17117e20ac49148c18d0206cc0238f1726b601247a78bb50d0213844608472a6b702f413e892326b64dea9bac5090a1e3df2975c029006200bc7a78f170a1e4b8e15480bea4130adc1144fdf8b7a0f5c4044fd58cb211ca7d3c22f05b13c9676394071e493e5e25d8d049f1712ec7b24f698d8e1a643ad87269ecb140497a49cd854e142405e49a1836606d44d089cd03e6263a4d0c1df03d226827b0c1b3036a1bba794c50927153abe0d981b51d4726bc0ef89e09d4316f40a585c30b2e0f5c1ef82d91d9a3d4c7948f651ed20afc2bb8d5e9d3b1a5c3934e978ece14ea748c1b70372081c03b80269ce70b4406a4e6b8caa1aaa4cacf571f76165479a48b38bbe0fec3f340f790ee22ca06cc0a701b23a7407680dd1ce6019476640d981f203cc0738e6b00ca3a42053c995014e022c1e781b307ae06d406c844f271d03664ca80a7011606cc0da83b3271d029e7ac80f31eb206d41b280a71d2e3a8a053c0a7132a03dc51083df07ae3abc16f82db01b23a82757c0a7132a03dc51083df07ae4ad494282d91d4309347504ea381ce3a42750cea11d5e129c7514f3d9f063f042538fa094cb11145324a218ce2010c2648a209d4f04649b440f7a56a)) (q (ReplayFast.packedGroup 6 0x4aac78456018dae1c3c7f04a9d83664a342f88a9cabe70fe414893b30fd13f7e7ef95f31a9157fe0898b6cabfb1e0c3f485d70f3635a2afdc5db0daa1fa2afcced507a6566aafbc26504da01a497055f585d251ce13795e090f351cc1f245a9807e0502278c291299e21e42d488d509e157ce17682e919f957c62ee80a32a2957be1118378abdb1aec1344363884a21ec1b154e38266538aaf5c06d02f157a6137828aabcf1af43e7505181464142af2c4250e1e0b12af1c42d24c157861fc8ec527663c5a6ebc41d084a375aaefc35b114515f60ac857ca53f10b494f55dd9a56028461b52eb84e24baaa8ac52705e210943879514abb705ac11b55d98faa265c9a0860d0d2e53a2a86d50d08a1575e2dc80ab0139575635987cca63f15343d5878f263d574e2369204aba34cdc03692608273101409c80af0381573e49b92551ced57369dc81d29dd3019c0bc4ec3807a0232746cee91d1a036c76155cb801a033aae4c06527714fbe9f79534ab8f0cf41f255c5a7fa1542ae0d1e722be56fe0c8903eab7b1b0c13455bb8daa3782adcc06702fd4ef630693bcab6341e480d80db218d568e8df91bb0e6246f2ac7c26d04ca01a49ce469b80d21a6a3aac6a50ea9562e1198378aae31ecc4cb531d8bfa3b8a1c3d31d070e20746ea49478c1a10ec4a355638f2a55ba99dc8790a424ceaaacc4092969555e37a88c0aaab0f4ca02554982d2069aaa2c79b026e0d4aa9ac6970f7554ce36c8e38a9f71e6410e83528d2b4d0438a86949c63149c71854e9a51a0522a71c21b06a5532e21c860d251a19448c9872105c552d63798458a95316bc2c754a588761834a03547980ca01b40d254778d861f3a277c78f1da9048623684ee823f0484001811ea8c71afc3b55459826e0c74a06544384164b8a95ac7210e3e4ad2a1fc5ad2aa950ee0979558a8731f6c13a83e4a67711b446a84eea4fb101ca468c9b24fa16b42e587e50f063b54aca83d326750d8e1b182c2a857204c728542782ca510aa12c6d704de0a329bad3751ae150465d480c7179d50360af953ea677498402393b4a50706dc18e9282a327033499d421f843e04cc1a95155a32645541ae91dea80f326ca02d26101263e1a9fad1a723561f7c8d453e38c1a49c29dec3e5271749849bfc0991f0d04a60948139004d4dee20b841918c14dd60638ccaa6b713747c34947928e01bca31535185da0be46b84f4f8c665042716cf251a2a3d3c716534f932e1ecc7b443df87b60f341ef9290a677032c01344f3a66e13cc0bf531f863e1e0298ecdd3070e2e3a569cad315aa194297fc6d71a294bde3d8931ca5d70bf415652e3863a009a95acaaf0ca14aae09480269c5b38b4ab68d229f7749347dd939aa5234a6ca3c83e4a517106420a8c809fbf0bb41798cde9f57105c7d54fbb808a02ea7dad39b249a01149da4fab882a35027cdc91310b93e3e6b080c719653e1e99b92611efb01b40694f79809212227b4c60d0876265c99b92610f6201b4a1f4f61803a05fa7aec5090a793d6629e8e2323713d5e17c82f31a513d4e4cb8e9d26812036306843b10193d3e2eb86d70fcd3d063908650827717b409d4f178db63c5a79ac40b016a0ac2797c0c324c13ca638e83010ed504f6203813c9e4b1b54ac74f21826e15c278dc3050e2e1daa11cc6511e3208e41bc4f198f5a1edc3284f17814a0a42784c40724991c5e38b871b0ca13bd6212958a9de319d4a6549a1902e2682735c6831cd5056e02f815a8e1700343854ee3884a555a76fc5f7251528d632b8a349d4f0fd47534edb880654e276cc5ef2b453b5620395329da71034a9a436b82160daa767c05b27e93aae17e8eaa9cfb180473e4e77884239da460c40911813b3603194e29d93175cab14ec78806565a2abc0390aad071e03381c69d8b0fe4ab8413d8bda04f2344c5e52a8d01860308688920310b49ee48f583662402350c1b511e9142e20081c4867f19cc2854107867e041a239c67508e50f1e20183c68997132ca2c407780ee1a8275fc04f263d3aee217932f28762022757c42d2b4d3aae21c872104624aaa750c6070c393a469cd95b3017504ee926939b012604ea73ec4270ff5075e11681d69cef17f4a7d4d058c0a10d44044bb58bc614d430c4a1588165512501c71d26810d8e92a87fd0ff216941b188a293ff10c4a7449a188361c3c1778920932f183421d8808932b16b42db89358f365522463c16708660dda460c7950fd922fe20188bd885a54e245cd26106c921be1ed83cb042a0ab2430c06f27391bfe37f8458905710e438e88068eb31ebca024695887618349a088090e325012347c43b2871142e02382a9044113e627c850b0b9108ee11d9336820f041c3bc45c380ae50aa239c04d28ed0f3e26589348497019c082819b02fd08ae34c87228373002c97640a788f2135a041c7230f62543a029c35d045500be0178e7f0106029c0da93890106029c45e8fc51172014c251938b0a1e20ac0dc81b3016e09f42708f290d2a11cc12540838106014e06c88bd1f8a06cc0dc8f29016e22e41a0827d00a6280c028806b00d2019403393bd079e3cf434786910b863a8478443cf837206cc05b827d271613847e288b9105611cc43740539f8a22f41a088b91e520f3c029808d0eb211947488835876e09923acd38b1f8a06e40d980b704fa) (q (ReplayFast.packedGroup 6 0xc0c42384252c9e5afc4a4887d123e0312423cc6103be2f3a1f3c385076a0f9c727475584de211a1f3c42d08a6100446383852b363abc726880f07ce35ec6cf8ce9116e2f821f3ce4d101e115c172842d08a610041f388c7070a3abc1818d6d177a337c692870f263a25244a6925b105e49d43c194771a161f3c29687549adb203c1958363179e35b445bd5cf116d0cae36b8dd70fa62fb46a080a10bbe09bc195964e918f0e141cd81672016115c1e588c7048a06aa1c2c38521192d2663881e316912e465c881e319992cde63081e3166d2d5e64081e316ad0e162168e4d070a3cbc6748da51b4e24741fc82f708023cd48338303073234d41b18d7a9e5f0e94ac4491d969207bc5f04385ad7a0e121b1c70f0fa61b5c137836310e22474ab980f50ea50e1679796ef0766393459182f72de61b5c1fa880f0fa6115c18196f10e1e593c137838506c62bec49b88b69e5f5bcc7268b230dae203c21683992ca2115cb7882e5084a09bcb2796bf129221f4797564f901e593cb4191ec96472c8c0f78bbcade72e440f78c36ade32f3c0f78b36addf2fb40f78b56addb05b4b75c06503550f0e01e81a2865706bc1e1832b037d5ba61ff95109157182c9f3427f87e209fc198832911555b9e2019670aa07100ca8156e587d20ce2b71c0d72d0e473ab70d6a31b2d54ce97f95331a555b7e05881c2adbb0c840eb56dbab66464ab6cc167034d5b5e1538310adab0fbca8d567bacf6368a062c26f01895b4e1f787e6ada301249da56cb8f565b2ab67c7ab0f6a1b92b66d6291d855b2e3da86e2a6cb1a749b2535b8a8a11b42ac53478b724d6a414c26f07e220a279ac401268d1bde37b8f34ad931e1465e56c787ea1fa2b62c33f256559d61db840f290259d4b61c6b50f99075e1d081d6ad83103c0569481004e08d635a807f046a09a2b0cc3850671183e30785c8921f504c134487996da56cc0a247f9aa5a55bc20787d5036610b483392b316da11541cc810706060c2443c47518d4a5862062c70f263a1fe416182c50ea61d44062852d121d5afe36b83f924b60c4c2cf87e6ad074ac43639682abdf0c54278431384de0fe43e888e710520ca4a1242c190a621544148881062657bc16056bd880210b4b10c3b308a538e697f8e391a561b6473252ffac421b5497f5621ac4234a237fc40d0dfd3bfe2068efeab6b007c00c95b4ad7708641555689845a0e7c4635351a6a25a246a456ab8bd21464b558516ad73086413256b7876e1afc1355659acb23752b5ac01f0032033ab59c7792d63007400b80d2ad5f1ec49f356ad8f9a097c0d556ab88f214fab54c38506d15a9e1ff830928395a9610c86fd055d5a8e1c18dc6ad2b0c8c1bc4337862a0cda16ac8131c9d036617e82712532036415586e90df608143ea82d507ca5a6cb4a56a189860232a1bc7cd286e1f3ab4fc56d0ade1e5c2425613886e190c32487232c2524ce4998262ad3b190c3248722ad37192c0128324ad2b08c4121823f0ca21e2cb4a5699803a003c05c5697803a02e2b4ac77d0f8d5a4e6ea8ec91b9d029e36180a6ad230e0c6ea564ba4ea1e84b25568f87ea3c9210bc217010a09b2b46c2190f3d5a2e3dc87ccad134d441788e02aa0717aca8140b3842e02cc15756879ac21c3c7265685807a02e2b41c6330e494a8621692a0a7330c2421683ff27315a0637987eaacff0e841bc567d8eb21be62f786f8acf70e0c6e9565384ca594c13556798f261f22b3bd34105a25192b3ac7b729011be637c96738f221faaa40c5ef08b21fbc37386f9290159c6214966f87321142b36c6930ca151f63c987ea86570cbc195947d05150f0e1f883c2acd70c3c96356698da61b6422c8c129e5f1c3c77182c50bea3cba6ebcdd71a8210846ba56678766100c8335661acc227fab32cc7107063202b31c30f0c4559861ed81d6acbf33cc1c18cfcacbb0e141c48db2acb70c840eb56599b6620746e956579a9220746b85655836a1f5c21d860d28ca4d0417093372ba205fc08583e527630b4c04c4847883a1c3c2fe93b08787211c42588a310ee0f0ab29c04128250f0e1e1832905154ebe21087a3275e39dab28c30308ad22ae45589430fc5369e6d1880f1b4d593e407870f23dd59363d087ccac971e0c3e451a5a34e1cfc8d256498f2e1f3ab23c53f2341591601f813eac870c1c9c0564180ca034ab1fc10707c958f6293955eac77130c2c75639803e004405c563788560c1c963563588563b6a7a0c71f1e8158ce1f58290ac63002c0a0562fa1c6425406d902cac5b0d44025834eac570b7c16d806f271158a600a800b0175589e0108013016d5896726852d1c2138de1fe94689c5b38b471b4e239c463932b11c93724e9588636d8e36ac3f09dc056942eac3b02ec0e4561b85021f8a334c66d0cd20d4ab0cc52d0ead3d5e7ab8cfd05ee380a969c6d72be508de23c92d282e705cc11b56178a7e46dab0ac66f0e05584e104820705b558461fc82f70dae24ecb07d3b30fc556d606895b4ac1b19cc381560b84620b7211cc31b0f321e3c11c53fb8fb64fea0b7c17302de009ab04c045008e0d4ab03c4092a0d4bee2f492faac0b10eca0248738016034a13dc873177a028c68a4099813209eaaecc5f3036654b4aec86c7268121ce0508872ac07029436c85d52a294aae09e8407036617c4a4688f50e16) (ReplayFast.packedGroup 6 0x3141f3934128ca520c061870d1eae0c441608bfb179e2fb47d5881d04de3dac8d5918506b6536a160c1f3014236cc1608d4886d3380c0f98c3486c710449d043558efa0c92145c2c3018a10bcacd828b1b4633a46d288c717c20bdc36b83f926821834a3280a10e1a49c406183b11af6115c1818d35058309bc20e8d528517031421782c30582399461b8d2b2bba0bdc0ef8ccd132e4d0430694650f421c349389337018637540a5828b1ae60b16b3b951e85170c541f981af04de107416294db10fa21fc2ce884911ce22540df828b065e0da2160cd1b05860d541d884570606211c1378b57018a10bc22983cb05ca0fd43e882e106c650446178ba90bfe108c1608751062a05644148853039d0b0621187b305820dec0a581ce86c7077c659435585860d5436b83b108ae0c0c17280c5085e566c4cb93410c1a51943d0870d24e24cdc061814b06c61a5c1b643638dae0fd43e88bcf17da09bc20e831506c60b142cf887d10fe239c92d8895284a1fa4198836886db18341fa85df01423e1c39393fd280a003431a90830442418c198832f2b065b1a1b1c41d16f10d561d8845706060b941fa87d1018a30d49b18d71035e4d04306946504de1c3493880c329ba374a161c7f127525bcc59182c3018a10bc3069337029651940618f2f123a0d54b7896770c450d5617b83f90fa24d0438689970f4209bcab896ef062a1074a6d82c5035e21fc57d88952d510b0e61a81ef171d09ee3eb836d06e20f94169868e81331f5c1b6837107ca026434740c59ca2031416187ff04f61bfc7698e4d05f2205c7ac427b818a1ffc959809f0b4a2db4089952d0da655bc3c18d0d2b660b0c0f4827b1eae393440b888f06aa31244f089e518e20efc1b1966486ab343420781b30faa10dc94d95a7155e346c1aa83eb1105223e18888172dc51ffe69282c28b4b4eec161433987e60ce222cc3b703550d8e218952d2ade19bcb3a822d276a1c1413c86c705c50d565b681232db656aa19cc5d929e50b0e6f6827b86aa54ac06283552c6a0d541da8363018a100c1aa900b04f63434a9686d32566027c3fc8dd708ae0b9422c8b6d022655bc3c185a506720b0c6cb43398e1e2db409195b31a1a55bca09952d0cde4acc5058a0718925b0406393b50e0a3454363852706711696062827b2ade0d8c1aa8d0d2a5a4acc3fc8b6d024656cca09866f145a28acb608d5b276a1c1429386c72d0e3e3c19cc53d21d10b0e1f883150fa61c3c137957316f221c443a85a524aa21ec44787ff05860d7c19c445999e635046bd8c810e1e09bc1f88e1484f703141aa8363162658d45ab8403166e2d24805875108421f4c423870f05e209bc5bc88c7074e566c1e98b37169211643ca87ef069e51dc2f7821d06ca150413d80bd0e0a14b4363909896f309bc18a83f129b60374a674b57835e06c45d44459966e1164460827b017a231c7598b7896931b4cb3486d908b2077c6534b37977a077c6244b13818a22fc1aac0c506c60ecc20187d308ae114c1728413085a10a42158b3727522d5cab7952d1da62db495987830da60d54089809f16261e545a44b1384de0c541f894cf2ae606c443a8b13111e58621b1c0c508061f4c1b1900b1ba610841da8b909a1717ac2b54b918806402c6e9845708a60b94216842b26c6332c6b8952d1da64acc68681b10da634a404f8da304de2de61f88315299d0d8e5af8b8f03de1fe461a40c5818a0edc1b140c5818a393a147c66f0f3d03161478e4d018a2e446858b789a4b07cc60f4d0b85f207cc73382fd1eb2493c60f4b91851e031473380d72d0e2de40f98c1f249e388c29e922c96f303146f6428f818a0a3c49ccded123f07a465948f58be204b4b6f48b782c2596a1f3c3e703e607a45d443e797f6077c649428f818a3d5c1b18e6707ce10dcad3828f1bda07cc1f78c1f1b8e39144418e77254a49f2441c41b1b8e3914b708857a4da39da147c3e7018a0d8cad59271019616b46f681f3183e2abcb4483cb1f76082c14743e7818a3d5c73383112dc50e1636b92ff2cbe52346744363818a4e8a195c3ef07063b24940935e851f0f2c19088f523250316062828f06564e641da8b9086570a3c06295011c9a0cac1cc8dd7070a493c1da880f166e0d8c38782f10a4e176c36a95152a361d4c06e83bb24c90e161da93a886c7329c0f18b7886574e64062428faa5203161c283b507ce0e14726845705ca03146958ccd03be109c3008c370802114c2158d730e1e09bc06382c51106220442b894d039e1ffc0a587a12d59031622b82e507ce0e14726880f018a31240ef84270c022ef4200850b08a6348c2158cdf0e1e031c7718949129a496c4408ec9058a33a41dd948d2a3638b2062c3e7070a3934062832b051e10acacd845318e2100445b428f8dae0fe4407845705ca247c200850b08a60f4c49c83631a6a04bc64d95f9069a027cafe820d051d24e66bd8d411b9e5234b018dc4923f0fe4407884706c61d465f681df19010cae0628e4d0dae0fe4407845705ca0f9c1c283031bae0cac285891f06c631846b48ec9126e24fc92a882f1cfa1e8495d87cd0ea20d9248fcc811a825a4c063893886570fe4407832b06c6211a062c3e7070a10a4805959b08020314463cc71116f077c5f0428fa7660a3a062c385201610041ac8e4d0dae203c22b82e507ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe14868487f8d9a042c584886f876e1f32366c10b1f1e03143d8810b09fa2c241db83110132493c43787510d9a0d942a083870a5a43bc430941f22a921be1db86c304be0d942a081ab0a5a507c87146cd8622026476980c50f62042c27e8b09076e4b64927875106ca150429686cd01aa434487284470e7e37d46f090e708da1b1c380867121b11b3606a86cc8ea30edca3b808b249606ac0918473030601d426946cd86ca150429690e90e6e439227ece0303d2332a279c27b07c910d6b1290ee870f36cc0f48c80870b0d7c85e437184364dd40638c9306db207466643638ffe57aa0c0c2970216031421a87b3262a0e840c082cd2cfe082c19187cd0d763d04160c9e503d229ea0c0c10b018a4c5473987b303020e8414b809906223e3c2058ed32736493c153836d1c4614f487790e7088e380cadd8e04852f0264062828b880210bcb10421bacae35ca085c0c50876183499b94650132167414b8f352682265c0d987d704364d447ab871f05a6102c927929b07ca09ec085813910de0a2c31c8700843703143eb80990c1a4d04386859d052e3cd443f946506c6520c21d933703660e1c10d82c1052e0e1c1db91ab018a026430693410b3a3cd4a328363290610ec99b8997036609ec1b8840b0ea21b0c35d92b109fa4734b3d83852d2236921c3c297058203143eb80990c1a4d04386859d1e6a21fc1b1838709e63da227bc3ad29f513ce21d860d266e0b84ae8817f020a008c4cb87a926821f5c7a08f590d7617c48e381c309ee13ca1c3ce0303f22e3a160c0c50fae026430693410e1a167414b8f3510fe51941b1948308764cdc0d982c1070e086e64d84070436024c94d9426870f0b041db8099052e3cd4062859d06c65964306934128ca520c21d9337132e06cc13d837108161d4436186bb0f7a4ac41c384fd2cf620741c18da489fb03149a080990b3a4ac414b8f351c0638146ed83850a5a585a1c3c0c50132167414b93f5234e39943a2964686e3519421d860d26821f5c1f282d327150b06062843b05c21f5c04c860d06c64cdcae881b302fe042c160840b07ca09c49c542c1818a10ec306933705c20d8cae8817f020a04340118099052e3cd42ce93290efa265c3d487d726821c3443f94652906595420382c109fa1c7c7a086bb03f2380c67e8d831c0a0dc41c386d71d4e1efca108df489fb3da406244f789fa13dc8e687412371167621d81b30fae103c94d95d8870f1c1ca99853d1c4646da1b8c2652c1a4692160c37126510a5e16082e5018a4d04386843b0c1a02643eb838724e2167499b96771da6251c205829710fe1b32441c0af025a070243fca9d15b62b5453d887f2da91b36b3b843b0c1a4cdca329341132e220c366827a90ff2b6c56a881d14f50e1e062843b0c1a02643eb83872ba24cdc14b887d887655c4170817e852f102c0d9810b020a0a5c0e0477d9cb637ec40e8e5c870f0b042ce80c484f70dcc13d4371acba0e1c6c142c1818a02642009067074a0a964cb840120ce10ec306933706e25744a32934103661f5c13d83e527620a5c0e082e126050266152887d111e21fc1f387f1018a1834938934128ca520c21d899701320edc3d482c104c609ac10c86c31e8214fcb12940506d34d4c7f980f320310b06062887d07ce10ec3069337132e02643f8887f111e0a940af93410d2e5744a3283690116021429f9625284e464c145938501264ff431a82af05624c246f681f305f230dc16091b8854b21f41f380c52cee21fc3f8843b0c1a4cdc0af927126825194a41899701321b3413d82a5081a220a366c99726821a5c306843b2ba2519420282152b890a9643e83e7018a1fc41db887f0876183499b815f24e24d04a329483132e06d404c87d70efa09ec14b8883053a0a9413486c30f7a14fcb1291770d9a0cc484d80ed20611b3684080ed203d0a96062887d07ce4d044cb96770fe221fc04c94650c1a49c4a41843b266e057c13d8883053a3a743668635054a06d43eb82970efa1ea41db83690116097c0cd853f2c4a1f3c8bb879f2d5622548ef88c7865e449a44ac895088e0cbc5fd90511bc122568ee873f23b5223e4d781f314f1220e1db843b036a1f5c94d943907ca0a2c3ac8295010a57b243fc9b103e629ea43ec0992d4e0312439c00d10e521260cf93369073003400580d08fff007400b80ce8df720e401080ce8b4b1bec3c887ec86db3e3c29e8e2321a10d6e269853e8517464c74e4099818a02641f3859d28ca4d043f8860d24e2520c21d9337132e3d5c145836d11820d6c988436d8fe20edc1b6877d0b4a1d4412c866d0442012c0d64751876e594c3e745a5876e099413187bd010a066c8a685a522d24424199916e8b4b1d442d2477d97c207cc6c1475186620cbc88945a5a352442c839833501422f822ced67706210d8eab880c481330a2c062842f01323b6c9d442c38dce59f204cc0c5085e0a2c20187d7036a265c9a0860d1d8e519499b809927620f94797827b82160d5204cc27b01310b065fd881d18690a2e14582c3018a1f5c1f381b5132e4d04306843b28ca49c499b815f27620d8c1d5835b06da0b041dfcc3703e638121b6ccfd03e62ef21adc3e70876183499b815f24e24d04a3294832cee086c1ad81f3136226bc8c9435b94f629e48c9421b8756086c042826285830da436b83f90fa2) (ReplayFast.packedGroup 6 0x53e27f8c5e30c393e6e0fa8baa9f1f114ca88842f0f753de630195309c1f14ac2928e0e99d30ff467484509ed717a42b54f69a2fe1f7c8c04f61a33a1f7c8cd4f59802e58c27abc3ff2a193c9625481912432508c8af4eb387fa33a42294ea78bc215ac74ec5b70c393a6620187ec9d0b178492f4e73876a579a733c00d0016021c1664e6586360e54a924e5d886e1834a32933702be464a161c3850586265a717c6f3070938b620194b49c470e0c2254e1b8872201a70ac6930931380e37394b08de33b243c286f09bf70e9cafc470b876e51da2d2c1b30e1510d620685a4883f107c21a48b7873e22da6edc3ab29c5375e20090669bab049ca064dd38bc23a82167c063059d373e036945e8c4f19f43134d39884234e26a1c41b082e10546a1487fa04612c481a486f90de42fc87a82bb218d21be43f886f230536ce1fc87e49b4f31e473b8c989b4b0ebcaa24ad5824a2b526d1c5f90bf617dc6644d9f8cea12226c1c43d07c9127e03a849e9af7005400580b69ae301242424d6d9ada46d2695d5b11a563fec077904a940f143c503488f911e35b407e8ffa9adb223c8714d6997c22f9e8118be72069354e03a81d49a57037c0718ff49a530ba46814ce385da0bcc6714ce987a60f241a74cc7803a003c05d4109821205025fdc20517f531c62f987f2986b0ff49c04c2f8a4a14ac6014c2d896a47d2094c12924991b767cd86dc97c32f848fd84a9241d2fee10482ac97db2f848118be7894e40a25f0c4af096a47c25e7c5cf0b9a377a5d4d60927692b562a78ad497232e445d982ed17612e4617982e9178d0d4e97a8481264e19d41a94b8f9d5a03bc7404b798be64acc0498e9096af19ac24343698ba6173c2e68c0e81eb0da49a980f501fe3fc25a4c40728860d441a7820502512cde102943084771a7c497823a945b08145164b2381462e62589c4850022194256dcc47198e1b6c6524ad5863a5252462c63311892a762e885d30b9e305a067c00d0016033a53dc5d10ba617346164a2d840e098a515d20b243a12bc8164a0b8ce21202503c6711ef10fb61f683eb07de2f024f2c0a501422e8a4d8c7d7063651ba4d7c1f517cd24762928bf2921f0ba46a34895880e06cc94d92e307c9223e07180eb205921fe15e82b9233121be15f91be90c30bcc1768c3a90b741e4144916a90ab468c8c382bb23c91df62e885cf0b9a38ba3a8c61116111bee2fb85788d9b00547b044f184de13c227ec0170016051a21ac5ff02b2073a1c3d57310b63b8a1c2c5eb28f9076e0da84f303b50dc6ab794012a590b3696a81ac854b0a9479a42c99dc64a9479242c1a54a1f9a14bc66f2a7a1c0204cc099052e37b417c8e4c84331004b374181885e3cba085c4012b2d0366b5a86fb0ca1031603295cb011902660858099018a060410c84392b6a0b04ab787910f16036495a880681b30264160956f0f161e44a9680c5043210e40c082c90f661efc3de82cd06e2022c1358e8501b23a6496d887e86e3042c58440d9aade1ef43df87b32a5a103cab1826b04da3a1419f80d910fd0b3629f962523690b06062809903020b2408582c116120edc95c82cc86db01b40bd42c1818a086421c82e101320604164810b0f661ea43d78b0905820edc1b68385059b0dc41664385876e51dc0458751249609b4a4681310cee1e7a1b8c53f2c4a37b422391a086db10e4ada87d70d861aec29f96251e820f7cb1582db049a0da2166c53f2c4a46e210dc67304410866062809903020864ab1956f2a5a0e1410d42198432086e08580c5013206041648b09076e03547c792b90599086608580c5013206041648b09076e1ecc3d8821923560e1c7c790ce84331ec43d982c916120edc16084fd04360dc4b2c877d083a03548618447192605642ff81cf10aa220410c86c31361086686482190e6e454c1b6438782162184a0f8387230a0d748a343858f661ebc3df87bd2d8a57da1b6ccfd103a34aa166c53f2c4a431210cc7af0f663a4c86495f70e6e1cfc10c90cd21961b1c3ac42c9880250720c0c10b0132031414b81810d9a10e458483b706da201c40482c9059a0b442d6927f135e10d46e3886f0d86097c29f9625070a0384819443582162c241db96590f9a1b0c12f853f2c4a0e140708ded088e407a1b6c10b05822c241db84fd018a0bf404c87a910fe0db448e89e5291a243c21a80dd1a3603a46f681e9199a599436b91df210a14248f644358132031417e89e50be20edc21c90fd111e10d4a3b808b112910d629f8434911f0edc881873921de14fc4479476921f17c417e84391ce60b2c48785b910152796a998e230a7a1c1c915487f8f5e1ea421c87d72ac621fa1b6c10b09fa37b40f4836c936314fcb12934b21a1243e93f83b711ea26c4a3b808b121d26c647a927f076e14fc4d8826900fe4e243e781c3289614524d8cebf044219cc28949af887206cc3eb840f2ade1e443c5929b07ca5a6c7a043858a7e58941c2491d8d8614fcb129226912b0b341348677040a3d02447c80b220616dc39891012a9a4bf470d487f8366103c2f9956f0f224a6ca40929106aa041c00e800f2c391b360c0829702163e3c366810b09fa2c241db83110132493c43f87cd0d860d942a0852d244d21fe366810b09fa2c241db83110132493c769965910fe1b0c12383650a8214b406a8385a1da)) (q (ReplayFast.packedGroup 6 0x18c79640eb848209541288f5b00820b6407587a707b20f8416d84950ee603fc79b47a784aa119412c87db0fb2081434c956b0ca11dce1ec84950ee603fc7b7477386be03fc7df449580ce130c06a808d2b4e404a075c2d90482094412a90471eb61ca407594291dce0d7c76840eb8b760f6476580eb1e6e130c45c42d987ba0f64120825506f209448238f5b0e521f6c1f087d7092a0b643d3892928520aec3b98ee492531f6c3eb8ecb057a1dcc7a147a7844e34ec76584c301d63cda24ac241208e1ca424a82271e71125612082511eb61f6c3eb82b7092a3d1c15d8fe90ee71a64396449584823ce4120825104aa411c7ad82bb056e0f741ec837900ce24a46dc808b08ca1f6c3ec87d7040a034c3668575092a1e9c328872d0ee619dc7f34db9848209541ee83d906f236e2823c2511eb609641208255120a19cc7e1504583360414a384f978d2e1cb27c8c7db0fb2081423186790ca11d3612c8fc28ce701043ed87d9040a411423286730cf2194433d86992512189498c874d1fc23e5c7de467388ca1f6c3ec82050ce6194433d869928c24c647c846738ce619dc82386831e7e3d143a19416a08f4a24a2e8fe2a08b41148238fa30ac63e12830c6810d063cca82ec6250e5e035a823c7db0fb2081423186790ca219ec34b904725123cfc3128a210e9a3cda823cfa300c63dcc94490271f9e1d349995045a08a4c647d650458d024c649448fe10ac63e44510945b1f79409e7e38a211f6d3e4e79c8f5b28523b72793cfa51f1212a47414cf58cb2195c7c949f7a97e14c436749258d1a3b3c39580be8e8b100c3f741a18ebe068429a80bd214106863a28535017a3fd429a80bd13ee1d7c3ad87610a6e1cbc98389251e4e01940d09027208a42b4837908b0cb233d2822c0bd214e195405e902720da33d605e86830d562414822908f0e520194a438ecd001a02341d88cf4a08b1ca405e8457211e3b3467ac44919e9409e03281a11e9140760208264910f221c17d50178caa0a8a808c28526ad3d2684784a72111068697a8043090a120c04686750bc209940d08e9d9d3a15ba793c535017a27dc792c0e72095341e151942899eb0ba467a49258a6e4c1c29a80bd13ee1d7c3ad872f124a09047928f271a0e039c8234d078d0202f432d86ab120a4d646838285209a01749ca4f278482424482e82851a0d3c9684784a72112010c242867504921f3a775c28520c127de3b09078924b01a4a4182d701aa544ca1a489d8cea3a123c4c3a129051d1629a8761017a03e483c462d8d9a3e1a315c1412b36051a2c4c8192ac9161e1d496428ac71964253930089f710040e044f987fe0c3422a44dba66e0d92265c4090bca541a25ec43b2b350896217880883a3181c216933681070744041824d2339020e04184a30e9208949028f25207d0896041824303a208941e7c2472339090e8649218844b1ef43a4808303a24324865822529560f3c1219045203a404401d9126879f436487b4225a316409c8f98247295646c407190de83a31ef43a48083079e1afc25192052486489c0e890c9207e48640188f25284652ac8af90f706ba436498582532301074612c825f2302471401d94b310b21ca4112942324321a347668ecf056e43dc06a853b0a7e07447f84225a9662164394915f125a0d7402f9219044a52ac15c90f6879f128c28d90cb2186096412f824d284646749029243230247148af803b06ba017ca5988590e52165411292410572198487b408381060f3c25e919c848709641219016897b093425e90ec879f020c9138083079e3f4487684cb0d76128c02184870bd2097c12c8fd30e921ef4921921923024714198866309f2216442f872911424fdc496835922be136c2b7925f0a96527cadc44db89b6092a27cc20f294e0a1485383412479136e3de924304b246043a4833104be155435f86bb0d221eac26d858922be063c31544db8ac6132c231856709f213ec26d923d214e0abc3288745217a28321e7cfd10f7a3f4c92187890946508c8af87490d761a441e7903f2302064410294bf25ea155431583332262126423187ab0b0e27dc328462b86ba0e3444e862d0e5218aa3c4c7490946508c8af835d0d760cc433183cf0f12121c2aa862d2b7e0e32316c89f113a2494394862c93ef136c2b3478980520134872930a8107118c35f84a30d761a44a5d8789295641f483883d907a21f641f087db1dd6020c3288b131fda0814103850105663c9c7a482e31fca0a2415f89f6a0e33f44251878920e21e242518691037141f6a5d90a6a0e3419435d87bd0d22121c24284ff09ea159c84650658b0e543a3c4d4bb09461d2435d87bd2216444c021825904be2884265848709c215548a390b12126419483e90ad20e20cc43318285041e216442e885f0e52244c4938ecd0f1218bc17886dea28f444c12f80f32389449e19894b310be2284a4e5113a07e52ec07690a6a21752ec1268247221340fc8e280ef214d43b681f9219095a489a872d03f032e44c2861d0c32431436607191c4a19740fc90284b3244d432681f84a92409221603182bb0b2a221417d50c3a40a129491350bf8e5624b285ec28904b2460284dc0650119423692f8498a1031a349bc47498f82479a316c7890c5a528a3a2c7450e924712839c03b29654146a8e8540a03310ec99b4ff38bc6) (ReplayFast.packedGroup 6 0xc4202ec4af10750156015802d1d29014e00086a500a6015473d40539f220004352826b0faa014c02e8fa905420ad446287650a1e3e740788ea480bb1a9402ac67908c61f6c2e283e30b7616cc10293650f99014e7b980010d4a09ac0298fa31f2216ec33c820508c616cc3ed85c507c64d9432a867b1f9e01540768e9b297a03ec79b40558546500a029c72f056a11ac1f387311f8d00a67b9805d04a6000402983dd00523cec78680570d16500c0c8886d06fe01847c4803100fa128c793892b064e0e3402a941304423f6c31994d10ae50e36005804b1df6126c9ea406184a63cec0c880551d7e0c9c495405584a60a7c0768eb08053017402980291e72015415a867f07ba015ca01886d0e520dfc48284951e1e0644495832700c20b647c64061856a3afc14f80ed1d6d015633f83dd0e5e0c2c02a86250d5212dc25a84af0c521954030835f280621ac47787a50fee3e6475f83271256064478540619e6e3cc47998f8b1e7d0156482890b121a1ca4450837f28063c0402a836103220e3416c83271d7e3cc2014c0530cfe01741ee87a104a60184014830b089e3c047a1805503221d843ae8f371e7e12dc32a86ab0f8e243475c837f1dda00b403e444f80c2015c99984b5089d00a603082b50926195478780291e7d124e33f86a9120a1ca424994030ac63d0a249cf3900ae49da030c67f0e5e0ad42498f3f1e023d0c32a85630d5a24149ac806109b5158e25784db84563cca249c72f056a19fc02b93830e5224140148f111e1e4fb4257822b1e0d0ad63ed87d5056900a602b93830e522414436837f0cfe06444958327092649dc03e80ed27da194c014822105420a7c75b44938322015c9c1886d06fe0b64227c4af07cd08ae3ed87d704550f9e7d18f851f921a647c843dd80023a0215ac2a12c19014e02e825300020ad47408f3900a61a747e742d9896a5302029c4650fb61f641028f910ca2194c16c8fc300ae014c78542d99f8612d47c242b580ba094c1ee83d906ee000416c8f91043a401c24983e71d0639c415a8e7887cf124c22783e689271f643eb8f0d1e263c1c78290610f7615d424993eb0ac5113e1ae8191089e24b4a048fa4889f1f643eb886b10da21141bf93e500fa15d401887bb1f290f9e79d8f011e663cc40c8865929ad0b6679c867b0002401c02e825305b21a5c7ee8e8b1e263ebc2579409032221b4394837f120a03b403e945d1d8200b47f7829f1d723bf216cc001200e017412983dd07b20ddc16c835d1cde3c3478384af20be113a16cc67b285a1ca4482886b114218cc12980010fb61f547d1844f05b20adc17e83050e060f9c2cb8e831d123a1c24ac65514450f9e33d800107ce3a0c9f68e8687cf18cc33d8191262e12541c642d98cf650b4394890510da0dfc43588a10c66094c000844f07ce1cbc18582d909b5165e0008191095e0e3479383271d7d136e00086251d0606441c6807d092b0c9c0148220889f39bc7868f11095e4c4c78a43e787ce128c9f943e78b760f641f3844f1d123f6425784da889f1f5c22782d91b81113e38782d91b790f9e69d82d99f8612bc740405d800209ac35a820507ba0f641bb800104d619b402e87db0fb23e443288465043a1b0c2dd85c108ca165c1ee83d906ee1f5c5288a8f152a1e8c7bb8f4706ba3c4a10ece811f4612a47c2405d8fb61f642dd87d70d221eecadb86508003090412882550002128c3a6805d043a53bc1ee83d906ee1f642dd87d70b8241842c780eb0f761a5c7b98fa309563ce47ad8fc9204e0b6439d901685b3018c4968f030b2a3c4210ec74d000209541288241043a017400084a30b7617042c89444844f1bbc1f3405d85b20004251805d284611943a6825504a2090412c87db0fb208143e586770ca219ec34c8f5b1f921cec79c8f5b1ee63f3c7e48f8506be0aec32c82a3044d0b6612082550002128c02e94230e9a09447c8867b0d323ce47ad8f731f9e3f241af873b0576089c4348729122e2414313405d84a2090412a80010e9a017410ed06101d63e8c2558f391eb63dcc7e7902700c64e0c32a8743054501760758f9100ba3d6a075cfa3094e3e1202ec6330d2e3e8c1f083d905b6128c1e884a709563ce47b98fb71f923e1415d8a211262409c22782b11d5a110c1438cd680831d2c39d8fec800309647e190470e52095412887db0fae3d6c00080eb0d063c2c02f94a327ae08a42ca8f751eee0adc7cb40018482094412a8f5b0ce6241c45d80010cf61a0c0209060800309448238f5b0e521f643eb800101d650a4114942d056e0d6410e805d0d3a162c3dd405da6b21ca42ca942d06b208a415b87d90fae01743dd869726fa3eb202ec7db0fae15d4249805c843b0d6412a8f73208e1ca42ca935904aa09441e885bb07b216cc9c18ee71fd21e9c2278faf088642042ba824b283e3bf4926821d01162fc4a0281bd1d8108769ac90810aea373a075c2411e710106120846500821f6c3ec85b30b8208147c886511e6219dc10e8f450aae4114776400181d6128424a800080bb3e5c7d640018482095416c80eb000209447ad86731212222448388bb0fb60f841ec87d71e6601747658773056e0b6c34b8f911e623f54270844328820bec079827d27be3a6a3b9cf3300ba3b2c06a85bb07b250140798e9a81d709040758f39092b018c7d142d99eda))) (q (q (ReplayFast.packedGroup 6 0x170a029c465229e014c1ae89eb2b56296a312c4650b8b039c870405b88ca018402d920f04be46cc1118fa31f42128c90c87470e7a484490982d321c2414428480df211d0b4e32786470c8218e4012801b0026192c010853f0a76034c06887230bc60b4ca65405b88ca006c01085972366016ca4492130e6e486202dc0130946006c03084650b2e46cc046825b23aa118c8f8858722ea199401d86390c96008402d85c310ce4bcc491821329660dbc13e8327242a447cb1380bb02621424a96879e8b870614232858722ea0184a04914f0336447c2e0d491088e486202dc46521c2016c00d86830b0e45d43238641004a17044339409045250b49c1914f056e0afc1ac921724261c94a32880305c2060a2e0c465211e118c8f886650076191c31c8025002622ec9798923042608441b7827d064e484488f87030e0a4acc27081470aaa11da2c3c58708ca018412c920f04a246cc12a91d50886165c22b8a808b2f11943a592188b0f018412c825104aa128c00d8013011a06143978465241e1a0c23191f10cb246cc8ea86390026110c2c38221064e415a2c3c4652366483c07390e10d0609f423291d52366110c397846323e2483c32c801b00421aa4484888928160bea2b9c4a72359158e8da84a52359155e232846326e1136e1ff955a892b45e4142922e89270a0c85143e787ce47d4253921c87cf12ac25291fa80c3128c030846308ca0f9c35f8be088eb197401d82850dba40421f3c47507cd113e3c9844e88eb1afc232846317cd113e23184691a150f9e2518061889e018429f421d8a120a9c05d406188c6119410e83e7089e0184232846308ea2f8425184930ece03e48d9449389261254a8e449b8bca1c0224ac4650a1203b4847449388ca006c233846308d254742f185c90a32181c9c480e121c111d62318013004212a423a85e30bce02e4076908888eb119c23485c90c0e12a400d84630042034407090da80c311942318bed206a08741f3844f0946191c320801b08ce11a401084752a3a178c16785c90e46181c81c89db01a22ad455f870f03d20184514830314dd11d600d801300421d9c29a901b00c203cc7fa807d0171113e2328463089e408c81484a52059113e2328463089e12b425991f0889f119423191f50952482a1f3c46508c63ad21a1c46306850f8e39594b287bb018c15d891b0b290f661fe8586871b177ca7688b286ff10dc99b434588ca118c361808b09a50d0e7c28f8325190b3e3eb860525190ad615f8a28823f06f40ca811e8543470c2bb914484571b1c36582de81fb18cc31e870481e3067cadc40ef880255d203ec5e71d424e22030c06101f2039c7fd4061a18e038480d405d8f3a399202cc3f90dae17443f340558cbe4042029d14f039a4382027c6050a7d01064008722806317943a240298d8a1cc436f400187ba000411e80f91eb500060188029049e3cac00080f91ce100c61ee8029049e013c0188729120a01042578f5b250e3f4a020c0310e52241443388bb009e00a4127804100a611ac7ad8fb707ce12dc98c40418082014e0298f5b19ea1a0ca6986a9096a1cec1f340538fb21f541a286770f3e15547c28659096a4ffa020c0530caa3d6c020862509463d947e340538d063d6c02086a88063015c0278029049e00c425a84af00a50106397874b008208ac7d840539eb616541f340318052093c027805301f21a0c02b8f510062196402a8f670d5a1964483890d11760dfc9ff855705b21554779818500960d0c0a28105031a3c0a02ac6590fb21f541a286770f3e155423a92b729a5014e014824f1eb6015c2ca805300aa03f47de405580a6013c7c880290d2e03bc02e805900aa28d4030807d067e516c754407da8b63ee2030c6790fb61f541a282151fc63af4287870880b3013c3418057285a014c7c8869700b2170c15b805d27ae0d644829359210215d40278029049e3c2c7c9824f000216ec1ec941f280a03d202ec0fd1f7d01667c8869901fa3e72029c0570b2a013ca148f910b860adc0778fc90d321a5c0298ed71f5e3a949eb80931efa3c1a029cf91009e015c2ca8053120a3f2434b800128523f3c5c78edd27ae024ca568f0a80a7015c2ca8f91009e00a412b80530d2e3f22029c05500ae16547c880590d32014a02ccf910d463e2c7f040558e8639aa029cf910b860adc3eb905d0d45013e01482570002093c74180f91ebd00a602780291f85013e35a82050cda00b4129804f1ee600043ed87d91f221944029821d1eaa0f441ec86c308a229947d8405380a612a43ea87d70d7e1b0c5488a93152a203c7e940539ea20f441ec86c308a23e6410e8a64809f00a47b98001040a3a0c129866d0d6a3e4401687db0fb2194410e8e7507a20f64361845114ca3a3a016c7db0fb21194b36402987ba00a47c284b50cb200b41bf890d29a63ce2016cf731e72015c0cc82d880533dcc00086a504d6014c1ee804f005200b40828f3900aa016432b8fcc80b300ac25792e5030a0b3c06d806d1db9013e0168569009d015600086a504d601547c887d50caa195c75e8fe3053e143c462405580a60f7479c84af20d500b679c807d00ba00b477c404f895e01642458f910cf619e402786a500021f643ea8489297e1e7c26a8533064e08541a5850300aa3ce4030807d832e3be2030c07d262e20dc15b88a1287a) (ReplayFast.packedGroup 6 0x128c00d801308c61114496808d02ba3c7c78e90bb05a645f20aec18502ba0e4444f92f3056a198ca59820f00760a148fe42b5a40201f491c415d865e0cc4897819b22b903fe030802904c2093412c825f005e00dc8d1916b230647148de806301fe216439493832386115c22387bd23821f7c1988a87118228ea07fc46300c200a412f91ad04b245ac01d802f237a197413091a3094618e400d80130c9602fc1b782112966084c13e910f20f24704193808d2c4e54b4098879e80fb0a1405f40538c8e19042ca8229056e014c9c1872710a9014e32386410e4e48fa027c285124900a6029802f009e00a4878807d232a00dc03084a30036004c046818501fe46ec3b08305056a48c207fc68d246a118c8fd872f0c72004c767886b114203fc13e84950442095419394c923c103fe3468ecf10d2222415c892505f645e4222825523c101f6030824501ce46ea029c04f0e5e00a4017803700c2128c320801b0026118c34084a721b647f432a805300fa4624124824523a246b40ae80ff056e4b841ac9205088a1aa44858223811a22840c2838e82bb118c01b84a7009e1a0401791fd0caa1cbc48486a881ff1cbc44482fb088a481203ec46300fa039c8d6407d88c61d84185830523fe0afc4fc4053806e129c2318061009e00a486d802f23fa014c8b98285235a09143b0830523120ad48ff40538caa1a043978251048246b46839188809f118c2328f3d005e00dc2518053094e47f4323864108c6013c391920523fe1ccc55a4053805e48bc029923101fe2ad2029c46308ca3cf425186470c821c8c027c53b0a7e178c167402980a6118c2328f3d0946006c0108029009e01f491894df05a501f6027802f245e01f407fc733246901f60148ab4809f006c01080d3006e129c014805308c6119479e84a3009e47fc16b82d2809f0adc0178463006e129c8fe86810052018439886c5009e462403186a680b710dcad3404f88c647f41248245048208b48e891ad22e6296c1428a0f25d60ffc2028a8107062922014c01b00c200bc01b846300421cbc02784e101a60c1402d8681094e46b48fe865501fe47fc03e824122e60a1401489112b8501f632a8681056e01f207fc681056e1cbc16b807da312018c151822880b7008400d80d3006e016c342868d24620b5c8ca405b805e48bc010801b00c2013c06983052376118c8fd82b70e5e004c251808d006e016c16b9235232a018c114886710d24bcc444807d22f2125405f407d8c72004c12a91e1088a0bec13e828704424284a46962680b7118c8fd922f0cba46ec15b84e100c200dc918922f0d8a016c3899195122a0904488849502b9016e34283dc809f004c251801b00c20234320864b004214e406880d3086e280c30395a72a262124a7a402f8946004c010802f0a12013c82880bb0e5e1d943ad827d055201f402d40eb8b5a493203ec06100425a14251801b00fa14e202dc03700c2118c02d8681094e436c8d6917323fe481415e865b0d5224144848729111250a417d9189088a09248e8405ba3f646ec918923522f243c405f82bd124a21748ca888904920bec22291e0805f03fc01787650ec603aa017c46700b6141423486d3005e018407f82bb0b92128c111853e8577191c31c87d507a20f840008fc30e06097c155422380c2006c010860701a2088c15d825f2142037487842bba0f2037486342238042006c30380d101e63c9207fc05b0a0a00dc251846508c6129c7a4834301e646b43b284630036008429f860701a2037486d405b8946013c828876500b603ae8dd80f32141016e01b846508c6129c7a480f32359014e232846301d63f0a027c76320a100be030846508c63cf412f802e806f01842328037231e09148d9824122ea0934907846323e212c4905805310ba244c02d86650946165c07f9211050a283c157905108ca3e8c7d086470c82119c23484e10a0e05742e49213009e1c8a07fc4a308ca018401b918f048a46cc126920f08c647c4258920b00b6414428480f3211d014e232846323e2199401d80130042014a02dc46508c647c40308037231e093490784b1241609048ba8665007609148d980130042016c029d4c312464044847827d00a5016e00984a3003601842328037231e09248ea8245236609048ba824d241e118c8f8872f011a0614332885f25e6228448384430d520e3c33e83592426520c2e2403788ca0184251801b002600dc8ea83b7011900de01b872f08ca118c8f8858722ea199403084a30036004c046805b2366097c90786830c4d016e1c0846522ea088c23191f105ca0994221872f0cca00ec07f920b0ebe1d8c909921105760a144439010806f1194030846323e200dc90584b1241e097c8d986390c82191c32592190e9e14ac3108ad2806f119423191f10b0e45d433282231f463e8403084a30036004c02d803705a6023490986870b86475431291b304be483c313d219030a111c3549491120a447c394819b2812453a312c46523aa484c11182e5057628c490c84451502342421592968b87119412d83b123662a042249218806f119423191f10b0e45d401d806100260084870803723aa096c13091b3241e50a443392f32986248c847827d050a014e05d8509242100de232805b0b0e45d403084a30036004c31291b304be023490780530336447c01b88590e52)) (q (ReplayFast.packedGroup 6 0x1c497747c7a69a15843cf47a78a8a17dc2bd47a58092281c24486750fe5004e00992628587004c1614787802639723b9c0131ccd1d760098b128253004c094475980262d223a6c01328850b3600982cc8e8b004c44a416f802605ba395c013284d1c8e00996ca8e2f004cb6747138026520211cc01304711bc60098f408dcb004c95546e38026464a36fc01325210f7e00983de8d2b004c34a413b802604ea36ec0130eb11b160098a148d5b004c37246ab80261c5a353c0131e351a460098f188d1b004c75d4175802605d2345c01325a91a1e009954e8d0b004cad7468180261b8a33ec0132709052600981488ca3004c32840278026009a33dd2ed0c7a137a339c6090f622012336c397261d198e93d8b5d03de2fc232fc5450caf175c37846538086120a327c50127c1192e325864f19ce1b54675464f8db61b5c6c9464b9b2a33b436c8da88c8f42fca594469856e4c121a0c00107c20f44155834108d11906035808c806f155401b46399c96357c3878e468c5f00fc033819b011918a62a3856a855b004c15882ad01264ba21edc3db079a0d32273d1052006061c80444e5801e4f62271c4e509ce4254271908889cf139c27491f489cb487c85184e523f9189e46d88d08c4b181440245c58c1a4cba2e1c2f1084a548a2cbc30925410e4e21483928b2b17e4771458987fe36ea2c3c42d09f10e4e1c994ae8ac70ea471b4557861e0eccab4436b86d60f92288c6bd0f99141e1d39594804b1744a8b8058802700940098aaf03f625da282c40128fd128e36c8ef488d30f84234449b8bae151408c86f0892b558c43c447591e64cd2234c0010559119e82191f8832f065c88344658a7a489a231c42f2aed113e2978e0e888b234c47e43e790fa40621eec43b05c10e3e3cd8f2087171bd4a96435f8de654b217dc5f3081e54b4a5a82fa868b103437a87ec86871034a8c42fb8dea3a4216bc6f525cd072620781c8856b0ff415a42d38876569a167c43b1f0d0aee1f7955085730fd494a8ec8856b0c6c1c98350854310b4ac242838ec24d02012c025068a2a32111c7a1041f17e42c4415da642185a07fc0ff1ff2038482740ff81da03747ff40619d420d92027c0dd01c23fda010cffd01da4132009c0610d860184009846508c6134c53781f9011625da009c3b32af60ecc31c864b0026181c216861d08a617942f083fd0035004e07f85e51576083c07f85e50bce188402780130bc20ecc31c864b02ba203c010898f137e1f3c0f1842f0f3e566c4ac40218c72192c0ef81ef12be27d4445801b8f3e1f3a009c15d003600840688abb0026008405c82190daa27540ef89a481ff18741d986050c06190432580ff0806114c21494f481ff18741d986050c0603fc55d86410c961f347c78401156a203c4fa81df137d03fe55d820f0c8e18e438080210c3a006c1d980d10c061904009864b0f9a3e3c1ff80bb01fe086685680dd2201083e310853100c105764f581df136d03fe07f8a9f0db6283a07fc6d50dae280203ec2a12365018e301858e80c300945464053885a5332027c6470c72141424d403789c211da017c6070053179c30e402588c600dc01483e70d7e00dc231806100520f9c126804f2312018c8fa8261005e09642ab825f0ac6119402990c30e9e2a0403e87bd24064e0c9a4802480fb118c9008ce906622922012ca81004a004c231835f07160e3c52d8327065e0614214911b043204fa029c46300c200dc01483e704c200bc12f84430ac5013e2318037005201841f38261005e09642ab825f0ac61194252804f243e014c03e8445218501f612691910076199412f86470c720094009807d01fe09f417587031d9a113c433886b25e622841b794b30426448c91183270f7a0514912818506be0e3a07fc68d00c602fc42c872905e208a203ec68d00c6191c3208a8100fa02fc4428a0f10b24884b53872924121c9203ec6470c7209f414187050e06425428884032dce1fbc52d87bd06be4892029c0370052118c35f83e6809f00dc014806108c60f9c12684a523221a3403182590aae097c2b1801b004201f40278859290a438a017d1d1094a4762014c03700c2128c231802f00520964126826101fe014c8e88f711ee6461c8f1917100fa013c031885921a61ca42ca822323c9014e07f80610052098412c825f005e014c8bd91810e8e11140ae4053806e083c03180ff00c200a4126802f0946118c0299205247a3f4c7e8807d009e216487b87290b2a4904111c75f05a5014e07f80610052098412c825f005e111402982850e8e1afc5408f57141d014e07f8445006e083c031805300c200a401784a30036004c3de923b27060d7c111886a841f03fc0308029049a00bc8cb919d0e8e1114130825f02bb115c35f8a8080a703fc030802904c2093412c802f08c6014c8c4918722ce465c8cd919d1ec21974198820f0e8e217c23a89270c5e1e1a029c0ff00c200a4130824d04be00bc01b80630d1a0ad4433859502ba014c3af923f2706479215ac26104b2118c979820f23021afc15d420f856a0ae4331828500fa083c19891d0857745ec8b88f690e8e111456f8e9915010ae68fe907323c5057601b868d01fe3b3c031859500c200a4130824d09461afc041815d1ee23dcc86982d323c9057601b868d01fe3b3c031859500c200a41268259005e) (q (ReplayFast.packedGroup 6 0x8a488c92112a901064888040924329f4297843708762592488c95f03fe2aaa2dac383062a5b92020ca6b2cc6257c020896b12220264215842f082617cc0f589f11386279c2fc870f102a14bc17885b5124125ae020895f1d4601040fa81eb131525965448a1f14fa258e2fc85c292bf132c0114041836a1f54020495592aa27240ff89e092ab07ac0f48a78926724945354929902239da493c01f1f0d24960f989a69237181470e4917876e246a2abc623122e0edc74986bf0aae471248bc917075a24aa48bc623017607e40ff897c920f40fc8af8189226123be0a5857a917317bcb4041c98be607222abc98114fa0bdc4fe43e7901e3b8a0ccc5d1102236ca020c42d08064a6a011c63b0c9a081448b804101760f9c3cf81990aae010405d863b0c9a245c1f3879f0332008c4b2898312f21e142eb83b3145a0b94181830912c6258413789072bc223bcaf94199802200641d994770119008e48b8041017618ec32683e70f3e004401181450766115c3e7825f0327064c81081952009064e0cc8193222d1d763ae818d0326441a3aed005030e4032331c3b328ed0f9e02094f10c0e25cc0f189d6878324fc4a18877116a58cc1e0844a84874f1432486430c761934310853512521d740088019011a450430383e7005222e4331898312d6261c409824287a301048a040bb808202ec1e8860722810f462f394f90366010400880230c9a53c430f814524f2154c92683d108164c942e440bb808222e405d896a917307e40f7899c87cf0064011860707cd02ee0f98954809f013c4938ab6809f2a0c53e880f1511010648b8999017601040278add102e2b8cace81f31371013e02080bb133207cc4994041933207cc4cc898f009e010405d891707de22e42f3924f0502551c17282fd03d2279c4e189d12c7a27c245cc1e91315013e02080bb13320edc48b86490c86544c4c8804f14962b7452e8a33070607cc4dc85e72a8e2b8c392870f23c9013e4cc81f313320fbc05d80411322544c02788b905ca269c2f39447249e4b64aa3851b124a296450e8a532abe297a492c925148e28bc1958ac4924b350c1f7896f124a112c1c18a1b2abe28f245cc0bb0082245c4d382818c9218ec927840b0e022fea020c0bb13320edc48b86490c761c0c020898103e622e4303951312ee0a044af80291335257e48b89770c9218ec38186432356257c1c19613148e293c50d89fb0e4a1c3c36b91c885034f241028a4b1422297420a8383062a469c8b4844b1e963d34140936092ef181c499897693030bcc17c8a0c808302ec027804106212496527892514be105422548b983d2275a020c0bb076e081c10480190046007c020825f035606b44c095471d4253e40c1969d1171010605d83b7122e1924321863b040e082400c864d003e1f3c3e6879f0bc2374cac094f12a8e010445c87ba817726641db89170c76193435f80bb0f9e1e7c6e981e903e6262a4ccc04f14d526461db82fd145a584c0458cd8809f0edc48b863b0c9a547c027825f0f9e1e7c2858dd313ae077c4d3490581a2077c4f687338dae2702068c9b90dae2642027c3b72af6192431d89172a561c0ca8f83030c86081c00880190046082c00f8b37035606b436189812a8e3a8430e94f90e4a03442dd8183120a10a405b806106f203fc04180210e66279c0ef89b28043013c01049818022008c4c0498f922e2ada4c0c5e10bce051a4bbc029137125be458925b154a3b2452040bb922e18ec008864d003e1afc3108e930f9e14d4185879f01764a9a4afc7b32b3a26641c1899a92b31784aa34933903a249cace89b29257081c0088019040a24cc74949298c86006429b92ec913f1e8c44f49279026207457049178bca081c00c801f122e103ca9686d312523a84aa3861d0c424e6c2fa851b0a12249c0688e912d3a3b4c16e951f1256279c4f889c313422722495c40f0bca007c7488ed32a3e07a45354929922e56840118878924f004400f9543296a02ea48bc917124e24a40ee89729253245c4aa81e3124d246e35f8e92922f249c48d8be9122d246e2f294f91d42551c1db891a924f179475089d6924b2a241c18a5e9237190c0088019004619340c187bb034e59e40a3491783d2077c4ce49158c125aba489c5310c4124460d987d5081e4a6a486c011003e02dca4580ba920b06cc4824909811656f2483c9810dae260a1bbc3c906ed24162148401253523be04f8e6d258225ba45cc0d108620b8a44fc3152d51202e370889f101616b42dc92c5079a1b4244fc3c907aa4b142d886d0912b1b8ca32479d8f3a525a444c0a501462f0a443c52f170522162978cb48173005400580b8853310b430395d103a224040da87d508060f1c963845305320daa1c7c38f25ea36921a8c31b072a0d4242ad4f10f3d21263e885d7114d169e27685a70ab520ee21b93dc906f09e470142cf8c1a0b3a401c7af0e42386a400c2e726bd05260a488088fdb10042f3913f0fda493209dd2612ba204ea2a7c54f02e216423acc01d002e1d623f6c1d1002624023efc3af034d1f6e30282248adf15bc74f856a8b6b1b4c97340c5818a42da043c60501ad02060438081004d0b663f785ad0b6a202494d86dc80af196402b94d505b1004e0498045002510362068eff086a4b14374865082931a5c96286c702911ece3d98d048fb3) (ReplayFast.packedGroup 6 0x3abc4f9496d933e2a2c0f781df12da0b4c4e549b98daa53da4dbc5cb0c391fa63f489bc8cc7118422e86629367254c60449a791d6588a4d2c243004e11fc2b6499d8f16155a4adc04924dd24ae495895a92ab178c75048cb919625524cdc49925de18cc0058484933312141ef499180ea4bb24c7c60113b125e634e93d092cb179430e496189061204005949892bf116c2308ec90f0a4daa4adc1e913b105060a094c692ab116c22e807b097124cea50855a8d134acc66384948c83010c320438d8d120e34495c1f3005e26a2344c68913b1249e176935e924b3abc4ba49218bbe176456446638282238c2bd438d8c421a2428d85310a6e198c1c689d90fdb1794750438d871a29b23f4c1ef13110e3622d845f15722af454b8ab313b2203c36a86ab071a26a2331c5370a62146c344845b08be1fa45368ab9152e2acc4ec85db0daa1aac27589a911a60fec49f95fb0f06198a3f4c89314d91a263f687e90d122af23f6d3c50fd9245e4b68a732ace267a3f6c7ed0fd22acc48b81e312e9245e2f281e914da2fa4b1a8a570c3a289c301870f24ae2aa23f6c7e9018e289c0f189752c6a1fb2486d4b909d92126ace89a88e8b17fc0d8846108be212447187448fd34f1455c81e912261fa23f6c1e914d91fa63f487ed152e149c55947ed921a2a5a3f4c7ed2b3a1fa2488ca6d12de2aa2486c7d10362116c230845f0bb623ac46684eb09da1b5404f8a7f29ca1fa2482c5e325b92256563813113691fb63008abc8fd3077c4d447878daa22ca3b9c5ff03ca23640d8845b08c205043e88ac9150a156c0ee811329fa26ea2d5d5050b551d16230845d02a215ea399c78300611cae6b180c719691c9627a918d26191c8e180855728c51c5e18582152b1d050622f8461114d0116022969702811c4e17e89fe8e03140450546f1881e2de2372c6d32a59052621784030bde0522371c40b27351b7618a92ac8d8b00f4032938d040e3b0a008c011131d05be008816e829300440a440138022004a040c01101011036008840c8d5b004444a413b802204ea355c0110fd90ab600882ac8587004416146a780221e1a34ac0110ee500b6008802c8253004409442cd80220b32348c0110e551a3600887228d17004438b468780221c4a11cc01104711a1600886f08d030044372465180221b8a326c0110d29192600889788c87004436e463b80221ab22abc0110d55119e00886a687a30044348428180221a320bac01102e9090e008868a84330044343420b80221a12104c0110d01081e00886c4840b0044778405f80221942013c011004d010602f93f8804707040e183c9003316b499b4011840e08240208011040a184400c820b276d004602082090432004401189211aaa24aa10cc20514f200641058205276d00661028011050200642ab420b8022245a104c925040f29ac102c0110c45036613795e480331924321863b0c9a006453c8ad7103a2b4a068d1f908ce48a425a90328177180c5da404f8dae497200cc01914fa206c5414019903e208456e401180320c3c1058010803f1744a8b8ec880232aac00c80410486008c6aa8925133a006431d8011040a36949e2862114e2121c531853514ce58e423680a321110066558801900822ada00cc0d1126601040688019003e192431d81b30816493c380804f013207fc04c8a670daa3f94488929a809f008c6aa802f2281007e40e8a6a8033034402080110412006400f831101b2086410389fd0dae02ec02787d7087259dc3a283d0817718ec32487031fca02ec00882090032007c4868745086e4502103c81d0e4a1b5c10380ba8e4b18ec32487031fca07a40fc80bb0022082400c801f121a1d1421b895a8433034404c820b83fe29aa103c90d03f2258206cc93301a3010410380d906060ffc200863b0c921c0c008801f016e006406981d90132206c10c81f501a10366020820707fe10041fe83030c7619243818011003e02dc321864d01b2082c40d80230131082e4828218840f010432486430c76081c39983030416259494d872506121c0c3f489c313e258044e047e98b76249a105c0410c9218ec1058fc506121c0a105c1b504161cce103845303d6264404c420b86121cca103c64d0c7619242168643085603642178955040e01041848703041627c44e189c10e1e1b5c924420b944a031c88191010e1e1b5c50b420780821924321863b0c9a082c102880f103602644c88453082610a4217842d0856297c4f8895f01b206c40638023069e1e0c3cd8acb0bae0c243e886490c76081c3818a1707f21b5c13787e921aa4304aef893693230ea4011490d880e04bc4868c9a931f100c38947f38bde1fca0b7c0cd0196009c0b796dc84d7407413540eb81d64cda4c5c7ad06460dea4c3c6bb2c91020e3e480830f9d260e18092989303103c638497d801e002c0bf4759903220445b44239872e08e2140c04105010a861fe82a08b2b20542ca454f8c16153a314c00f0eb10f7e2f0862880bb102402e428987aa0f7a02cc81b00b109fe144827e92f31f54a74431385d60c4a4bbc2eb2d7d1d561f88754847310c411c4129880e04a24b9c3f91e2d0f861d1968a87bf0f841ef414982924cba4b7c42f05c125aea0292a68def09c437b49658412082c3eb842f07c9257e5198a2f101e28da4aac6490c8610bc9cb4921875a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4422d846108ba156c33888d711b20ef41e288e111f21bec3d3836112be185c2928a3e86c3116c44f84610ab6237c4198615201606bc52a8a3f06c2385a1c6c1cb026204bc1c68113113e17dc331884903fe29ca424c5f708b6118422e855b11ae236447088f90df61e8442485250c2d212640f88111396265c545438d82822a6c5348a99109228fa0cec12f0262044c00c87d10282067454d8a99147e17dc3b98671102206c455182a513a50676200812f0262044c44f814108b611840ce8ac3148a156c3c288db127a026476296c714121b4c4b3419da57e16b40988525033a07ac2fb89dd071a22620cec42d266e06746eb40198282116c230845d15422b6429285f70b9e229c08981311592156c0d788d7013e02944708a130af6102c0a581ff03d64e6c542801913dd229e0a08ad9114e13ec0ff8a84914f050456c85cf0bee149422d846108ba117c04f84ed119a23842bd814b03fe07ac542839313dd227e0a085d10bb62a6a44cc46313e5212640f87728fd31a441c94663836207b442444bb8af2198c0e581eb0976142c0e585ab03fe272a2d5c131038a23d43f444bb954e072c55c948d11ea290c2fb87730b561e1430a8fcb08b6117444c8fb31f3e12ec7c0489988b649bc7c0484994e616ac51c47e9a54e0f2c0568dd50d22009c1e4947903a51e9621b865103a51dce2eb895e8b571f4422d846108be175c3c285aa8cc715e40a0866306be02641af85f70e8a07fc53f8815151616740f589ca8e8b0d7ca96845b0a162db495989530226143c3a287730ce22b1c40a846315991dce30a8f7e8e8b18547bd466389c215e422d84610bba10fc716850b16da044c33185f703d61ccc2e6855b11b223e430b88bf09d51cce45f89dc8ce3116c230845f0b9a24ca331c141013117760a08aad03fe29b22bcc57912e917661c989dc888b111430b4019885a0062222c44509d915fe5648811159915e60fd81ca89d7274c4e58e2d0a5e27a20a4c60d029104ee200842d027512e620785f30f4a07240268473091219c44c04393885a0064a2a438d8b9a116c23092b309f627bc08988110ab650cc30b429985420a920e5caad0283072c0a08abc835f116c230845f11d9050642487e903960e342ff8141072606bc0a88988835f24340e5838d028217fc1c9815914c210a40a582990bb206bc1cd900b17d20f2c572889906f50e4e14c85d9035e243422d846108ba15ec33188e30fa2236457287330ab105062ff82990bb206bc486855508b6118422e88930fb61e842bc814111c61f4446c8773130a156c445811b14990e364ec81cb157a243414c845d03a2052c2ec845b08c21f6c3d0857f11c623642ad8117023625d44458a428397243414c845b08c21f4c3f485fd09d606bc2ec85dd11ae072c49581410ab615640a587a30226046c3c181d1138e0ad44e241cb871a072c1b284eb0fd217f43e982990bb206bc0ee85dd11ae23240dd889f121a116c230845d097224ac0a0855b00f2052c0ac87a102260e4c1da81a289d726a427585e312421fa42fe889f121a0a641c6845b08c21aaca2a81130e8a273c453855b12ba232c46e4745921a13ac2f19455022624843f4829908b611840d885dd11ae156a275c9210fd217f444f890d0532234c4ab84eb1346179c35588a713a61d144b844eb92421fa42fe890d0532116c2308925036213ac46688d111c2236c47785e728aa044c2ad48ef921a118422e898d11de0742275c89f121a116c22f84eb09da1b5436d809f29ca26d44c985871319249649087e90bfa1f4c44f890d08b6117c2ee8925119a13ac27686d30db6027ca7289b513260ffc4b3c30d291e13e24abc90d08b6117c55089bb29ca1aac04f89ef09da06c42ee88cc91a71fa444f890d00621e0c1e386d30bfa0a6422d846108ba117c2ac88d711ba23842ee88d30af606c4275814b03a2274a490c2990bae175455c8a97135222a64a98620914f243414c845b08c21174a2a84010226402c2ad88d711c217742bc81b10f46271a44fc51b0c410e4e486829912ae25a408d839312cd22663e887a102811776230845f0fa617f4475429985322a9c4ac8abc8283118422e81408533243414c85dd0c0e1aaca7889aa8bbb1fa414c85dd08c2117445389dd131a04f4200850b138a54444ae89c702a6108444f88990af5229e45388a90a162a9a454c2991351229e21387e905321774230845d12ea2a9c4d48151080215ec09e951111d2290c52b889b113d1fa63f48aa88bbb1fa42fe8601135a1aac4ef42998fd20a642fa85fd29e22b0214cc299121a18841da8921154e1f4c1c695030bba25b42138ab9035e1f4c230845f0bbe229c45489491282592c3fd496d835e118422f89cf13de020c2ef8783134d177628d87d31572203c55985350bba2a5a490c6070fa61fa431094f11d42146c56085e30bfa177454c4299921a06bc3e987e912da2b044bd85fd03ba27740e8829902962484331496da9e2181c4ec81dd12e924ae3e985fd0cc523b62ea862789da189c2ad45dd8bba23b2492c45b08c2117c2ed89b8921b24ac53648ed88b6118422f81af014624323f4c603005224ac53687e90c063fcc4db89a9035e07bc0ef896d01461f4c22d846108be2494476862111a6146c2764925924a263a4b6c9d31d5e25c23f4c92b12da25bc4de87e903be) (ReplayFast.packedGroup 6 0x22f43188c0b0375232e66e82ed19f5229e21b82710816220c07587a50ca21a44aeb926081d7057c09180ea913306ec4658dea91170bcc17b8dfc909f33ec17c8d269097212c6a382f91add212e17682f11bf9177e21695768b2f178caa341bb837639221c3c067030506ee49281bb0c620a76181951e837722640dd81df196106ee1c38955037506fe1ff8596837722640dd83870c62249431083b52a3e06fc18687610eca1d9c05e88ed0b361f3c3e687750bbe035414e904d03be2b6a2efc6072a260a843dd863310a906fe49283870c42146c44c81bf0bbe222c425880f109d222e0ef8cc4909f0fec42581df18be557c652484b83be33222efc1bf0c6210bc302888b2a7253c41ff81df194a32ec63783f7188d06fe31883b50c420fec2ef81bb0c0e10b448081d12ba20a848338dd302be0ffc05e88ed0e0e234447788a7109606fc089924b0a75212e425884f10ee250c46f8d6f112a349a46fc80f11be57ea477d51f076a166ca448cd9001a18ac92548d1a15a23446b78e33114a349a44cc631124a22642159577183922661c38631124a22644aa85e30c42547caa385350aca035414e863921e922661c38631124a24cc47783b501aa0a7487b957b113123be30386ab085a2f34608953929e2566c1ff8c2717be23bc5dd4933ab3a3072495c3012c5524966f581f31bd60e1c60e8921805e23221c3ce4503ea307431888bd087e567c1c349178f4a16dc091945091bf36843c28e58917b39140ff8dea9107102c44143879bd60e1c72246fba76624ea1c3c1f5183a07ac37d863108c622f4664881111be4b0404f8dbf070d24562f892c111ea51540568123119b1a44a9d80b0917b100445e86308df718c437d8c5f249e32942318cc90e8a54bc66247459022149436a89628df718c492788cd0a16118c1c687450df635647198e2b1c6a3644488c595254a3b22466c8cd193604bc3f4c0ab0fd11bee31c8d5f1c8e392c21286fa921f0c1ca8f401980120062486c5f1258223d4a2a80ad02461a443d2484986165ae214ec84919610a5614a829d07c923be3c2947291db23b405280a3177523b668980a11821237e62f8ca5114a311a393c7271019237640d809891a714bc71848d18daa1b5c68948cd825a02bc27d46318c622dfa465c2f91c8d23260f48cb0913f204c40e8e608c6307e43c04019803218c2004c0190011209600c88248f032dfc3c0889e9133226472348a79c66203c71a489f83de30721ddc5d70f0a5b1a1dcc70f0daa149c178929d0ea60eec1dc9264912b0ba413789728f031e0444a4899901e392a44ac1e319610e1e6648cc518be311c40783f90dae55cc1c388770b3224fc3f34849818e357a419d4c5264e4dca3c0c7810d5637aa37bc3010ded2016328961e8f031e0472247a78a4a24623c0c1fb16fd1dce29785251c651d16408881b1cc11cceb29869f045a1eea38cc2f3121d1c5e0f581fb16211bee2fc881b2b25004e5b6801325651b262f982d68d1f1afc38b87cc8d1b547c3b286208ce3178c29a939085bf155c16f46638d3a198a0e5c6750901006600c81f50395198e96684a100e21a3a191c3231ded17763ea9607118210243ca85af0b5a1bb437082d90c860f4c3c088050e32082a2ecc6bf0f9d15fe3da87ab00bd15e61cd957a89db19242e484eb8d924b1225dc16912290e4e216860b0726014a230c07f004d117e0b580b088bb1af43e6868d267d08963d0822488b7194493040b1815a02c40134445838a0f24ad343c581260694a3c803d004d050604081ac803300644d4814103960f1455481fb12ea20442fc81eb08ba3abcad383c9038a07fc2e8845b08be29cc3b98a391936523404f8461088a29a2230c52514d111762e8845b08be07fc4e5850b13ba1dcc4e2948d1936274c04f852508890f1600c8aa9078a05040e589a908ba2ae41de85f90fa62db408984610362079c338950312f511860fd895c88bb0f140e58a6d03fa25d21e2c1cb0282118440a845d1352006425d83c516da2a1475781eb13dd0f164d4845d08c205040e588150bf21f4c22d8113026204b41e28a8514e629fc207956f0ce20d7c9d58f80878b26a409881130032117423081410396205425d85f90fea1f4c75783c50afe13ac4f743c582821f4c0e585f9022626a4200812d102a116cab7874527560f147c08671112913ae0d88670878b0ed41e244bb94ea36fc568446188ba05040e589a900322aa42fc84bb022604c40f584611d5e29b2230c45b08c227bc4ee85cd0ab6236447c86170a4a13aa25dcb6d157111760ff81ca878b08643da95d4877b182c029842d25662db41c9c013266d050600c8abd122205040ff81e903f22b3c4f182d312fd0e361868f3486c305a409787de835f1c64339419d8f42265a00cc9a9039612ec54b8579097600640c2852516da044c09892b3013e06bc0ff81eb0e66245a00cc5dd02822ab40ce84fb0a16006444f87d106c2227c54b85f709f6027c3e8845b08c2117422f852509da233446888e111d6236c3d381b10ab2052c3c18785072637ec4e243618bee027c22d846108ba117c54c852509da233447088eb0af606c40a585d8833b006444f87d108b6118422f8113026204bc1c6819d013e072c2fb83611532149427688cd119e23ac47c81b10c2e277414c857e86c3072c2fb8401113e)) (q (ReplayFast.packedGroup 6 0x26dc4da808c936f010c01f856c936b019c035953093474f6c05c89a2935b140c15749ab818e35924d4ccb9018e359a4d3c58d0b21268eb4b8178933f06b423984d2899f133c26a89938086367a4c7d0e523cd1636a5b858c931b18cca3a498981723b0a4c2c3b32d8525fe59980c71619006e3ba801a92f7443c8d1818b228925d6891902d0312454241ac5af11924b7c2c6409d804e18ec04e427384e620d21f9c3f507e62ffa424c6bf076e2122405c80b1be525ce40f88191cad25c640f8e5292db37bc40a8df28f3b17ac3ce49698a5e37ba4a1c9431919259e3048e1c92c7106c20a8c8692bf14bc4b146498a4a3032275c4eb0c9125762e985cd17ed255e2e985cd1835253e00f8df09287031c6a2493b8b2216340b69284926752fc15749258a5614bc70949218f3e1f1248dc61112351ae626884d50d72122248dc541089e489a488c40b2499232e0638d5c82c705b40b188ca91df0bb417c8b3891db09a436784d291bf0be41768c6291a71b54178875291a314bc2928de2919718ec95948c98b5e526a37ec6d100bd1bae37e86eb00bd231629785251c490d1e3e283470f9922f600095c69157106c2128d3891331d942a0454d8a9a1642445c3f50fc9213e29585251c190cf60b6833c8c7702ac31d47df80d65a823d7c5251c511b266f28ddf1d9235f2305c27105fa0aaa2a8c3d52ba219f227cc5251bb9136e92d8ec91bd1034e3df956e8027004c069838d83ea04ee0f58ba481a7004c069813b1a1e1d42069c13b0b12034a19ec163004d04ee00980d302760cf41c6861103f607ac5af881510362c64a9b8b16871b1b2426d81fb03d62c644088b16867b004c069813b2a5e07ac4b7956105670acc669881b19a90ace408881519a105c60b18123034d04ee069801303f607ac0b8813b160a493c0f581fb161618444b7956316322c5c3a28b5f061a542209dc13902750a9633e83e482e307ac0fd8013161a034cab080d32a5e142c4b781eb249e004c0b88cab18b232a46568c6b1222328a0b8c01301a625bca97817082eb009c0408e1882e307ac65b81eb18b632d43a28cb8827704bc56a8c9b0156009c0b687de81a707ac0ff8c8d002706d4305817701a6102c927813b086e09c493093370196004c0ba80af02720704371804b0b660aac15983e5060253aca70413b8f5e10b475780d3077a102c0fd813b08a613e40b882a506770cec5ca881b172d0cee4088815172504ee0fd87af02763abc4b78b86827707ec3d7813b01a505c6305842d266e05c4ae881b5027219f4a0292bf09f616cc19d413b8bf2182c216933702e257440298eaf077a493c20581b5071a2e1409d81390cfa501495f84fb0b660f9419e85510da62ccc9c385c3170504ee757924f02762d145a58745165504ee7578b330c1604ec757924f109e2dd43a28b88909f3abc764893724aa212e2ca8b82906b02ac04e85b10dc51ebe9d387af01a5202e4088df0900f220cad481690b26153c9e680710b5e009c04986e28fef01c401347af910656a40b4860b076e55240d596ed0246022c01380930dc616bc2c794ef0b211dee205943a81a7034c21b95a708eb07d4156c1fb15ed034e9cc939305a605a40ff81f518022f1c2fc83b701a606ac5fe808b0a5e20542ca82ad129e11d45fb47238bf21654294932126690ab60b4860b2a6253bc9f340d382d20edc0d580852b525bb40d395a707aa0f2418580d3003a024c15692930d1622ac0a3471783ea2fd2307c1f505af07fc5fa4097837617cc38c82d7257e4b9cab78b6d0246142c39181b30faa547c231878b0aa61c5c17d8765012e1884307471785ae06ec38c956f0f16547c76984630be64afc93f92e7067e100c805823501fa1eec38b87738c421cce95d853a8e2f06ec38c82d70be64afc93f92e7067e08d476d842b08c61b4c39180990e6607ac3b94235876a2db409185f3257e004411a80b085af06ec2f987190e2e38b416b86888e2f06ec38c95632a0621e42f992e7257e1dec66385090e461c5c31080988ef71c640dd82a78be64afc97382a70c4508c61188266828b005c0058144820f17cc08347739b46331462f8cc9102a170a399c8d30ee6396a391c1bb0ff21c6638c88c91bd51c6645e87ed03751bd684f90990fee4272351c7bf0d450d1637a8345086a1e2c3914709860a08c441a46df8e3a202c70e85ad10561ebc3d4868f041659ca321c4350c851a3e3218e1a8d135684344463b815e009a233c4352682110c4cb41078c6210e420781b30faa558c233956f2a5a1e2c3c880fd0d0a1b7c98a8107064a331c0e44467881e55bc37c86870f16119a318c435081a3bfc233c6850f5e386a221c7a90d0909e63bd810d0aa5085e755871d08721afc79488070f5218ea0ddc1bb05ca18c446882172a3e0b94221868f12361afc1db87190eea1f3c3e6879908ce155c3b785350e12231413c87bb086255f238cc6bf076e1dd43e787330f991a7e34f87ba8d1f222c42744438e32232a10bc1bb05ca18c4a8f88990d1e23440dd82e50c6237ac079844903e607a422186210a6a212c5d3883b076e085c9c690849097081c117c22f00fe5ada10bc6bf076e085a347c1bb10962344172863111be23b434781df03e63242347d5131ba60edc35f87cd0d1e1f3c3ba968d2b1d23b65fc82ed1799237e4908dea91a3) (ReplayFast.packedGroup 6 0x2e5c5c685cb169a028c36a88308ab71b54856430d8b8628c4153cb730ab6374c2e182a70ab6539407784010d5604f404f8a230b32180418686228c0318b43e993c52a220d94290857d8bb62ccc5908b4716a60ba413783f90db657ba2adcb73054e18042ad857d16fa161c15087868afb0a9c30085c30ab710fc3c085db29fa1004355811314464f14a88836516fa17f42a2846d0ab6235c4708b0d144e15f45a9462d884e1b7a300c599170a1fb42e1caf703be2c322ccc2a7145e2e12153cb731706170c153862d0b321b1c36a880f29e21ccc30395010c011b1e6e986888b330a9c0dd85c30c5a539420086ab013e2e1436a880f2a2205f42cc86c68c5b288c6e989591465170e5c182a7037618b42fe85c30d5610b41508b850bb61b544078a350e660b241ff950115d6544422986f516562cb41c0811b0db9170e15381bb0c5a17f43a586890daa203c39995010a4e286c2e181df15d51d2e15381bb0c5a17f4200951102fa2e1436a880f0a4e170c363cb33161a2d4ca8081590e0e4592316c2a70d8e1aac1508b850bb61b543168b8d160221e45a6462d8c0e10b4ae881d10d56166c99e887d2d3218b4a8096770d0a1c1c507907b0d7642b43a590a88d8f288c51986c70d12060436a8af70baa077c5838879814620c63c296c7067320c419c4771aa021cce38380bd141e42b237aca2916691a2658b81df15fd0a9e3f682a71616077c57a950329fa56cc3f68b0b16ee2dec01884030f2a1a24a888879277e3b4ca808b510ffe2cc40ac80c705e242d2153c771054d1b1e58781df15f10a9e3f684032a220a9c018878b265a224c51983c70cde03f438280bd141e1eec36385270e661bd2519cb0103be2c62153c2a70d110fde58f8b7115e62dbc1fb8b4293c72d6c58d8b55167e0fdc577478794662bda300cb0d141a1804acc894924b6278c3c34a3587ea0fec5764a3396420fdc5a34a318bce53e223dcb6117024b44017847a945f550c3444a2dab9e55b2316c60727a610ec3d983dd0c591666293859881ef55cc07b88009453176c36a83b901ba5452513cb530f462dfa512c3070c45288eace8b86943f10c411683a107a25a5250ec8392135285650a849894372b9caf88b048b33170c2cc9514942b1f6450a4a1394262cca50bcaf116c6046c5a04a158d324fa416e4a138e1e2e1a508c2f111de2cba507c0a501462ba2506c70f166528265c28b61103a2e0a500c7b10c4911be2ed846e93ff2fcc4108c1493fb0ecc76349fb82a6054463d4467822e2f6c08c8c0e822f045408b8d8e869310b4b3542d9869209dc013427597fa206c5ff41dba682265c34b860d08061f5421681b52ae20b64321846727fa09d4a1c8e992d66076a4fcc4012c4127d664a881b192d27ce1fe951093e327c440a881b1cad27c672988111ca927be0a9815118f111461e6845093db1e6c3e746e985de2efa2e2c60d08764dfca32443594064d3a1b5c60d087657449e99465036a1f5c20185c51d8e4ec41b542d9880a1f5c3ca88c1086a1ba416c49dd880654424e9ce7717d523962fb8e4a83db014c4ee41e191ca0162029c1ed03c2014c0fd89d307ba27b4410881516d527b65ca881916cd274e0f6805303f625bc5c18815170d259e2c587c4877b0c14a31405380a6259c0fd8b8703f60ef40f6881916c10ef60fd81ed00a658dc4b389d3170d07b629281fb03c207b40ff81f516c20a6457b41ed83c207ec0f68b8703fe07d42fc8b6115ee0ef448c8b8483db004c59041e783ea2bda0f0c1e103ce2c320f0c1ed03ce2d8402981e71a1e078238dc3050e36582a4f5cc4b0db633424efc22d04d107f6218937683cf07f40f389de93d320644108e5493cf2ffc4088c0093bf32340298d0f13bd27865d58815175d277e0f881e71749014e9d3896f00a627760fd8b72894707ac0fd8b0a80a7014c19dc1fb1665014e4f093a713ba07ec25183bd00a60cec0618b87077a004c4ef8595129a220406c83b9164d277e5c988a51649128e0fd8b8703f6278425188151705128e2fc81fb13c2004c4ef84a311e718445af48d58b9e23cc46a957e93bb07ec5c389e103f6277440a928e93bb17e400989dd09464a3a4f1cb83170a2bdc1fd82c88947148c25149e1acc64e9a4efc1eb160527760fa8ae893b707d457f41e183c22bda4ecc6d92a15275e2918c2093ab031c65b49d390222e124e8ca9d2a060da24e7c0a51645271636a86d9189922f605180a517711b7e2128b048593203c164409d8cfa02721dcc80f07711b1636293de88df2074237404b809627121a4c3491179041e36f810692c71014aae477b87561dea4afc3b7249508be182822e81b30bac06c48dd902a257a3d6c41912c5190639788dc86471eb419144bf897e1902389c2710e251f1e33a87c684ff1f4413f43c187d60f024e5c5e11d391256ad0849488e3105c20d841918cd11be36a96d2803311c42378018939336d4ab68cee8f0f2bac59d87871671271e08b8d8090030fac40049c599f20ba417b8d4a93871c3c6f749bf937e37c24e0cd291a9d26fe6ee88a519f10fce98f879900bd072668188a51bcd012e17c82ed05e63382023c2210096011c0e443ed87da0fcc67249bd9d7e134a02bc4b500ad0a961aa82a481cb431c072901a93771cac40a89a8937316b49f843db842a0f6c94949b58a8e))) (q (q (ReplayFast.packedGroup 6 0x17ac09b83af126a152c1c34241860a13dc38d82890aae0b7c16e83d304820d32334c12f080e06cc18d8431122a0d421f9c3af263e1ec497b87210e3e1a141f986690f9500963728025184125ce2e885d317811e664e789e518811e3e3c78798861b032c066830c91cb0c6c0b383952bb656ac0658125824a069a448d26104ee4e7a446c90304d10b7e18282de88b710dca2c899508b5202e0fa86488b4b2234448436da6da0db2094c5f10b4a04a23acc97310150b663ac8b86856b17e4472417387fa10dc0da831b02e60ad41a7962d05b1029e28d80a712491e663cc8685268126c6256920e911f40f480685772051039644780e51ad926960e99337229a50fa4b8d43f009226e248ad3fb0471240e34f87cc8e872c6c73b8b288e7745442bb920a8e6b568c3a187350e7648ba3a1d2370e8648c2115c22b2c29215e13b942e8dd3014c32581c90ea207ac0c081fb16321ba49959563027a215c4668b15061e5422466c5f70a5e057498e46e99632598c40a8b148d9718dc31987ba832f065c80642b38d961c0a0f6c5d11845042e3748b6710362da2029c053039207ac65840539022192c0e481ed056607ac009805312de3e6c08588150e4f07d45d7410b83ea1c9a029c01309c2014c2e78d0d1936042c04f896f1146334466a89c52a290ace2708dbf00a5042e1d38d0d02160aca393cb99175e2eac2128726914722946258745189d07b60f581ec8f0f0ba48a941ed9022192c0e4878703d91c8e1598cd119aa1c8c6604787802625bc4518c41195a07d45d195631b7e32ac3c38ca8914752343b7489783ea2eb23b7c1f517491db644b8cb883db204432581c92cc607b237dc76d0ede1acc10441ed83da147c30880132752228c5af86fb2582027c17546fb83f62c0a175c26f05d61bec02c48a383f62c5a44bc70f19691c560fd8b18872f0e5cb4541afa63e1ec40d786730e2a0fcc02f86b70f8922464b88dee911b206c4108df090f3027c1f5481183fe204242bc5d10b9a3302408c1c9101b07ac646464b839207ac62d4387834e0e1c93945298ba201642949516852b49fc2d9812f03660e9c1fe84290636141414a947a8aa307ac0fa8b9a85eb2ec417a8bd08677057473b41c983fe072419d8d331a8a1b740fa8bca8677072419d44bd836a220c20580eb24e25744b028551054a07041f2880d29c218dc3269418839312f432581ff039206fc6bf477f83ea2f62192c77f0649192e25e8857039221e432581f517b9192e45f842d0c22100448a87070c9622342d69455257e3ed4408853d2c525734873819b01c240ba446c42d266e1844408853d280a425c27d80ed033640ba43fc0ad119921f605180a119cd21e625e8dbf10af072441bc1ff1afd20462978d98901336ac4088da88b8b21cc84d44bd83921cca132d5c928a5086e132826b043501be03795a4839307242e284bd101100965dc8025184520262e281c903fe183421d94070e2d17162e2818103911b960fa86e48d0307d460d45c58392183421d81b528ca4f4cae885c52d621a040bf89b1080e4e4a340c1ed0d024e4a393c2eb0e4d072640481ff03ea0724418c42d2b351b761d3927f291a04bc64d80af0b5a102636e95e28393072430883af106230044f388150f2a102448188c117fa579c5f98bf72aae2fc41a98c2f176602f45c8846d014a41d444c90869063343440547f3906e185a204c795081255643f9883117f907265fa83af1a1a523405788570392382a42bc3612b5a52341d78d0d015e0d840dd812f1e1216b49388837080e0714a468bcf09f2185a41bc8f711f2495492d8e77139236ba404c1ff101120c636988dc90130a849d247878dae23723c0c5f70c2d0e4e1c981ec8ee3165461043938be251541c9939a8e9701645ac473383f62d1a393c5f90e1e1b64ac846f593ae3032374c821103e2e4a173c2e70dd10fae1f582e72bd11b962978c208dbf00f48a6455390e64ed2167d3d302be5194169860d0fae06d42f885ab059e026c2e485530c6e18fc32287a90c9a1c9a057c12f19363c2405780ab0b5a1a440ea964103451b769ef81ac8d8f07d4611468fa91a2ea464d44f3a2220cbc199916d2826472a19bc1b50fae10ec9a0899728ca13cc9e9432d862a0fc4458832d111a0cda321c71d0edd18f60d68eb90f9d15f62f489a4865b1f4445788b11146496cb0d4329a7fa18cc958428d87ea4da20d4c3a3035109fe13786d70fa20a34194827f0af90a363e89587065a583c14641118796044216ac2d51ca113ce9d884f28c6321fc816462d809a1212300d4191e9e1e7a2dac97d278d166644b88fe86ef0f2c1bb45878642049ca9f457d85d656322b7c5470add147e2f7960688f710e437c847b0d0e0f2c28f8685106e017a28fc78b264511ee31e87210d1d03de1f580f6808f103c2f99579008d10862da826f05ce224443b86e50521106e47f889722a50fde20d885685df1c3c17791ce861b04940d6413388720c32090c51f024104960928133004d0c3631885ad1af2202438f8642854f2e0423d8b73061a1aac2cc8587054e56040bb86012a4e2e149e282a1144a278c21083f70a421f4c507857c8c031aac2c38a0f170e166c0d086208b332dcc186890101860a9c35585992a4e2e145c186d50772203c3b88b328b331aaca93958107ba53e41508b01172a) (ReplayFast.packedGroup 6 0x17340ce81ff2aee17e427c87f2833b49c40b383a3033a16b409683c3038504461d196d881a7009402d80970a8a01c406585f90b9a2db4ad984b903ee044446b88d90296066c47088f90af6185c245851b09a2213a038c0250be206a403895a92b4e5ac41e4939b016201941db92bc80e301c401288f503fe034c20092c1085a03ac43f40d38352072406982e6841b17e44a740d3822606a447a85f1289e493405683c90d22074cae68065076e068a038c02511ea032c5b692b3024602b40588691041a025cad4806500e24af40698592841b17e42a281ff16da044c95981a90b9a22fc1af804b062225a430b88f911b215743c189810a1246d20d4c8f50222057c4028690822310dc3d29337024603ac2db8110819700940d481ff01963abcad4805b1bce340c6a786f1114a382a065c1a9004a025c2a285f70b9a1ebc30b88f911b207dc065801f1cad07de5b6811303c315743c1956e835300942f881a92b52569c02d96b107924e6c05883b72dd906a62f880970a8a07fc0d481c903c237cc72b94550226195a0f0c8bf1be506a64868df2833b49c40b389168197014c6ce402583ea306c0fa81a90392032c169802506d2067445f81bb0bee0784292820c83c3305c324801e833b4f4c0a582d327c61c640f0819d0bee3b7c474882d113623ec47f891d0c2d06a60fa80cb27a6052c169860d004a0da40fb88bf140606ec37a81a883ef0b4c0fb871927a6052c501819d0dea3b7c961861681971a040fa802503fe08940e4823917ea3abc6088c330a4a17e4065423983fe00942fb8bf5181a22fc5dc8c2310162462112c05b056a07fc0128bf5041e22fc48786f50419083e0298bdc82930e0c1fb40cb9d5e007c45f8c30804b255c0fa8c1b004a4f4c0a582d30c1a032c0a481bb1c3a07244cb87a11dbe0bd4471414988764f4c30687d7036a17bc50188b9268e4ce2065d3d302960b4c9f1860d019606ec0a486e5035317dc112414985a606ec2fb80530676083c372801e81974f4c0a5805302920cec38c85f703c2067476f88e9105a226c47d88ff0c2e14bc5fe40259836032c01285790351083600f8c2283533abc71681bb184a243c0e489d31292496c76486c6804b032c7578025024b22fc0dd4025819617dc45f8024819703440658719024a569c20983c902d256a4029833b0bf252d41078ec90f0a007c49b893d0a36495446d87fb0f424f342a788c90526150c2ac855d08d6044c1e28514824b032c38c805b02ee0492065c053067603442fc8545070e032c93895ab02ce16b42dc820d041e007c76487850cae146c49e811311b615642358515012602dc01e81a8841b032c93885b90b5a10cc0b395ab0de6083411c88730a66453476c926f0fd50cee0ff8bd8841f07fc5ff420d819610cc0b385f90de608e428d861711ee495410787a106a1032e19d81e10a3639dc3d189491296496c4168edf02960e340e48ec9041a2f4c0658bfe841b1bcc1068238871b146c029843704721b4c37983ed0fce1b1a1c3c0d10bf21b9430b833b11ee059c92a820f0f4201741a8c3a31c3d083e1078bf4861b3b8c72942258c2e23dc47082251dbd0bd692d8ec918450b9e6f8865f1bd5032e4a4895124b622d476480cb17de0e0c400420d879252d20fbc5f7183905ce61080d9177104965fa81c91a86309402e8951116a049417382f4824b0fa4225838317d501763b88bca80a7017402985d30ba2172c092813d03f6581c57f412580ba014c2e685d1024a558c0fd8b8a824b17342e981fb15f1017602985d30ba2172c193927f03d601740e496071759017602985cb24fe01742b186ee80bb049421b80530b9649fc0ff8a7b1db62572029c05d00a64e9a065cbc103ee3402029c05d03d60c9c0658d0d291a08341f58173061a192c02985f706a223e416f861686a3239c0ff8c97112a30fa186d48d193658a4663812f075e19a41f983d6841b523464d927f0b5a0ebc19381c9086e49849ef830c82e707ac02e80cb291a0fac193838700a6192c0b985f9193658a4663809f025e04f420383af071a0d44a3d895f0f0608341b2852b0c2e23e447388d926b60f621f5c1ff19150f6662283eb191d0e362ba83d6870f032c334948d193658a4663812f075e0f5c0658c9b291a0ebc09781ad27be101c0f5931f0482184444284648197017419386ef03920494065878f1bb61a9a092c79b1bb6116a065c05d064e1bbc0e484372b4e23940688719075e078473b87a3129620b43408edf0296074c06580cd02490cee2fb833b03c10b7e0ff84f884734cdc4b889a483c307fc4d7417383fe3262068c1f503fe300202ec181064e017437483d9064e017437480d107fa0b7c1c980972ac605cc0fd81e082e70ea40da842b07fa0c6c9fd82390c5205ca0f0c88703c20ad430b88f711f2495492d87431cee1d2c5ad41e1972a2e5c59481e10f010b7e02e847481a34be402ec3fd064e01746dd81c880bb01740f58327071a04bca4684fb013e06046df80d10c96228c65482eb18810346687838c809f0fe4027405d874e0174097927f291a13ec2d6840900ba52340f58d0d19560c9c0c08dbf19aa33444e288dd1a1e192a02ec05d117e1b1a02ec1eb074e184444b951f00ba1e5428f8eb32af6094438582530d9e0d942a080d0851317e4393413783ea2f0202ec79d00ba)) (q (ReplayFast.packedGroup 6 0x15c1da84031db65444215808b25761b0c925863d04d213f49ce4057876a100c02392b32aee54b4a88842b140e0382008c0791b7e004402b807908c61734012805306ca08e40f5852b024a1e14764801f127a16842fc88db0cae1564089846d28aa17c4656412580ae01e42318025024908e60f58c7318ea31dc2fc8528824b343c092405780f236fc03c8053008e08d448d4011802236fc03c401180f20094008805712de0d9408d82250a5217ec144422583d6225a08dc1eb1f35015e0088225004a0d940f581bb0bee046c44b4011844a01e4a8f80790806246c2f787ef00220ed48f38025030a014c02b89850d6a460434e9235065e4864898944b1e464812112c02500a6089211bc23710b60a1c7754237a2f6124c8de422ba31247eca04914a80af3afc11e825104a648148ce903f00ae48d2112c1eb044707d45ce420f876a06aa08dc20f0a52331465f811b0cbd083e5d58529175908360f58c8a840b07ac64741f783d6325a0f6cc8f1912173c28e846d03da23e430b85a30b42189a0f6c8cf11b2169a0e9c33d08b1066620b8c6482e710547114165873e277a0b0d5ff0ab90526281856c80f307ac0ff8078826f00946574135804a32da093c76d18b504963918c64822305842c340c198e631dc2ca864a80f30094646405d804a310a02cc6bf0c85009602c8025022201741da80c080bb0164088946500f221cc0e493d300ba009475793e300a6184429e88c50a1602f41da909f130e477c0768221206645dc12588c68223016421d860d004a01e44b5860e820307d4610407980b201743088a030a7a2314913405d80b201e40128611036a1f5c306843b2ba24f4c0af805d0a9216fc1da8101058a261c14094052d5501e601280590c1a10ec08884bb00f1044695381a92809040632683b7130d03064c3864c80f3040402c80c100a601e420893d308761f5c0da827b2779040602c80c10cc601e43068e1d00a6104402c843b0c1a1f5c012861127a617a40da816502be09ec02e93fb07ca16fc13b82430d2211fc2b887bd2c2a5aac289803d06b503064cb805880f30164161802480bb17a42e484dd0af9016602c805d1d5e049202ec02500b21c64222860e80b3016402e807900a600942858837026204440ff8db1254e04c40e283c907963754080814b0bda0c549d78381035a4f7c93085b70ada03040534101878a074a065c13112bd029e09885ed279615b43cb8d7080f30164012850b03fe37ca02ec0250b5601663078dbf004a184402e80592ace142c383853d00f2029c0ff8cfe814f1c1c03c80a70a4a48ac0ff86db1c11029e0ff8de280f314bc91581ff00f233dc36a8d0080f314bc91586d90a5e48ac0ff86d71bc901660fa8c2100ba183c2168edb004a30941da88c501962fac0b392712b5606ac2db85ad018601e40538059176e04dc1dc8bb080b30bdc02c8841020222f460640cb984a083c73b894924b601645db968f026d016692d80591845029e0d589b7024d017601285ab03ea0b5c1da842d1db6009405380530c22032c09a8beb02ce49c4ad581270b724534b5586d3184a07b45dc83f118461f9c49b925500b904d60e48bd702ce049a070c08b0d8609a496484d2814f07d40128611041e029c5e58135085a3b6c1da9347184a032c73b8949129a496c440814924c216dc0b994530f061a44a10819b01c105ce0b9897311162f020b9c19918450526061817281c317a430892610b6e15ac070847d2d560acca17413580962fd41f4814901a1029e012820f06b215d40298611086e029c76d83b50196049c10281f7282604d45dc41278f4a049c0d3413583ee10dc308815f0496194493081350b6e08dc29f892522ee0c0c106832f23ba0a148d0420da24a0a1488642058c22009405383b5019610dc76d820f06b217a42ba8053035606b40b2815f0d22194442b84dd24c216dc070878d2826081409a85130a7e1b0c4464135860608aa070c0531ed63afc23c8503124a45dc09a833121a2038480f4135a062038487540cb801a002c09a847f0d2a0b3429f803d0d61029e012835900a6029c3c98411019608343d28127076e069a106c437036a057c34886510ef22242065c053004a1e4c2088797086e17a40da8611001a003c005813508fe15f43bc85bf27f61c0c289895f0a7d029e01283590aea032c05381f783ee1e94093854b284107de21b815f04961944a1081e18b6e4982053c0250196029c3d281270349029e01280cb086e083c18a80530296057c348865110ae498405385b71ed63afc281917703c24ebc06841e18662488a065c13508fe15c2038c3e902910096012807103c20a6406541e183c2009403880d305a6167414c809703ee07fc4df41f78bee355c66d87a71ac90786012807105a6025c2fb80d30b3a0a6450188c503c2007c10641e180e2009414c8053106d034e0d482ce80e300942ef8071019707fc6f44071804a032c03880d303c207dc04b80252b52569c1e48fb50b5e05dc75788ab039217e49e687a10ff6252492d8ec9041b07fc6f841f783ee07fc2ef84f883ef07242fc85cd0c2e007c47b92551cee372c9388167086656ac1d185ad0aa63ed495f83cb041a088c1bd41e1804a01c437895a9012e2db408980cb117e0b7c2a285f90b9a185c47c88d903c1034e03880cb01a6009402d8097086e) (q (ReplayFast.packedGroup 6 0x4040ff8611044e01640298751193602ac04f80130e3217dc686924f080a07c43be812f03ce07dc102820d0daa148c30b88d5075e23e44a088cf0fc204843c183650c52050211cc1ff00b20584080827504720a1400881fb16810a160b081c9114e1cca11cc161020208e213ac1f5067508e60ff81eb18d105860ff81f502c1007e2fb8059003d0586080816117e908d64ea8c6484470bcc17c8c4a83e307143a8416183fe04040b0801300b200449d24161820205840f893a482c3040438c85f700b21d44008924f25b22f3c27c82050a8a007c30b81f702c223e20f8c43b0c1a0c9c3eb80590022229c25e41e783d632520ccc2f905e62c92099c4190331042e13884390e3a24aa080c1fb2d4e040414c80590022079a083c0590022041c0f58b03162a0bac452809f2582128a083c1eb162d040621789f900b200447344059844601644f48107044625b402cc1ff03d6041c02c810102161674ab18c688217040411181eb020e01640f889f503921e3c16683af114e1a3ca324101820e04040858235026633e211ac10700b20724377410b82021f5c11181eb020e01640f889f504ea0b140e4878f086e042c94183af043e1ab2080c22303d6041c02c861104fa040414282350a3e02f40fa8bfd13fe2e8417b80a503924d04a3282d10a7a41da11ac10700b21dfa080c1010447088c0ff8234844708e4ab18222846b041c38b4223846a088a11cc239046b0b3c2ee805903d608d463642cf859e207c0f58235196d0b3e11a81eb020e3232142c52f020e0164468851f1b0908e608387588447041c02c8d9d103235fa083d663020e088c0f5823905420b3a11cc1070472558c0f582232cc622fc0fa89e08473598c4f882238302041eb318107050a07ac1118059080634240e4422380b231cc40a8c76820f0a140f5805905ae041c0fd8223117e08e216bc1eb00b20724636428583d6598c02c830705ea0a640fa82ee847307d4576423580b2280c0e44161aade23643c1816080b308e440a8821046a01646f94239850a206411c8059046a25b2142c23900b2395211ac2d7050a08d411c80590c221fe40f58b5f102a1c5216bc1fb046a07d411c805915fa20545804235847201641938611050a100c16b850b0be654b4959833f117e3b6ca8f842b1da6015c11a844f0a820dc47da82d921d207ac09342d9847201644dd42d7850a07ac0fa88bf047201644f042b38afe2612142c23900b227c211cc0590566598c11c801d03f60b6211cc2b304720d7c10c838b0de21c6c0ff82b30472086435992b3013e2db417d80952a5a1b84369956f0f220e2c1af86f1081e1f54b3181b30c2a184c02c82d72b560a146d883151be61f4c6ee8d4519f20b7e1f882e909e10b5e09e843d2c7d07861db81c5026216ac95383c9035a492c9ef81e1014d007600e82fa85670164b3180d110321c5a152c01b0d961f3211cc0592cc61d620edcd7b1d85007600e8494827b0e8c1e887cc80b3184402c813d03b608e4099810708f61bbc9c9853d017a265c9a093d32cee1ea434286bb0f2203d40cf87ce847307ac0ff861503b604f402c8611047216742f9840f2a5a4e6c15980d5192a250cb6b8f5d05e2431211cc1f503fe04f45fa40eb836a102cae8888301d60a920edc13d00b2169209ec05912de04f416b81db04710b5e09e829900b20406080881b0d8d04f621789f9085e0164308813d0c8208969958edb04490ad6033817a841314bc2928ca880b3598c02c81ff0412167438b420983fe203202ed56f0f060b5a02cc059086a1d4402cc611064e016416f864d2ae218344cb93410876251ca0293d328ca1e8438688490296030c19b841101a64a9c15a8d451bd237c467c8ddd0f0a57d202cc3b70d7e0c9410b882b0e3a200c1de822f060a1ea410492cd00b214e4045805c864b1ec43e642df83d60b7a159c1eb03fe31520f8c1f110420aca0f8cd85103e36a2085c1f102150c1e404881b102a36b217acc75103631ca177cbe310362f92162c2c51042207c697427584ea208440f8c3885cf285c4e3811502322fda16fcc8d103e32da167c1fb27820b3a16bc3e925662db404f811308410b3e0fd8b14859b07ec08542c599fe206c68042c387421f3215ac81f088211246b28d1f0836372a159cd8710363612053c0a7254d0a266318c6508de3162143c9c31be50a164558d4f083a36da140c9c31a8909ee3d8893b0ce5092e40b82ee8487203c514423d8e5e284211cc8bf06d505ce67189c080f316e403c413d82364d8a09bc3e902e504a609e8128826b10041c941258c6e287a087c64b1a6903be087832481c313fc39240818b5a20d203cc5b109d500460f5801080bb26f413640258102499c0134011804a01e4008850b0edd013e4a28220802307ac02e81eb026e013c092801100f2014c1da8e730d7a006c33a8677026a1004077900b01c104d6008804f00f239cc0928053076a1af400d86770cde18d431987830a221e842e6843f004a061409a83f90fca24dc49e925511b608f40dd896f047202f40fa82431cfa3092121c9e529ce2e8a11ec5cd0a8a479c91a91812922157211cc96f0d7a14cc22e8769060e1cb209ac025024a0892027c1eb004a32d411c8135004a01e423185cd0a5e0bdc02781271a1e01e209ac125026908e60f580250edd0496008807900a6) (ReplayFast.packedGroup 6 0x7c02c801907ea3254ace8c990bfa02b41648c8a803f016400c87d10362031c211801f0802142ca72959d013e547c01482e5010e402c06a830901a2372418a841f10a620a468e40d1820e390c3c285d701a23482083c70f101e440a068c26f25a5007e02c80192b3a007c188804b018e034200fcdef249e4b642ff83271be61f7412183e7101e4a9436440198032007c09081e918c9007e00f8107024204ec9e280290c4232742db80d513aa14d40538cab026a330209dc1e9003104d6419813388da436a090c107003e006421f83272b3a4acc5b6952d0536023a08dc0011c9d041e00c80d98002247a00fc01f1aca006400f813305da041c08d85fd03d2334438788170ffa01c44a68c8511020e8c9348207189a08d406c411b8032007c083959d1cad041e00081e91999007e00c843f081e007c080913f2b3a359c0f48c6311be205c014952d010e5b5c09391ce820300046b0401f881e17cc00c843f00b244fc0f4801f0fea17f4176952d0da65b5c0608029010e03543b6872b219903064d0824b0a36021c30f401f803201640f4840f227e10fc176952d2b3a5b5c014808701aa26a409390cc803300646df80c100b222a46b2801f0032030402c88a9249e10043fa900b01aa035c080810719a2313411a8c851dc21d52083c1011356041a060c01900b203046b2801f0032016406094e5013e142c20087d3084a046c6558cd119821754293900b190a0c54a958c4d138a0b7a08dc01f003201640608401018e402c0808107a4ae372a080c70f1ca5030619380578a16015a00cc01f003202b41af8df0815b493c0258311012b1fd406a80d70502250c8664019803e02b46f887f5064e17cc207956725662db400c95431f760254047d52d0dc255bc337840f0faa06cc10c878b0d6604f4029401980022db408992b3013e17cc2fe87d314ee324c6f08d491bea06c421380c70a8a1754ab7952d05f60d0c3c186d3011e33f41f882e904de533c1488319062e21c443a885110f623ac46d81cf0f0e13642af81570e220062056c01f00b237c49598b6d024654b414d96d72ade56cc20787d50fea0c9c0d980290f165474043805301aa250c1d180250156012c14090cc80a753846c1401f803e014c2318e571c5a22a402c40538002014c000801f081e0304703913f249e02b417d81731932353c063831101a3035406b8287219903061af89b300b1007e00f80d1003e36fc0604057aac2015a060d561018103462318e568183142c193805900af015ca8e405980020262029ce052b3a382a00fcdf32b3a004e6f6800183fe0002008c3af042a1dec18586bf2a421d32000c1f500020ab40098d0f0021004e00880d10002598c0fd8013026a007c92792c1013e014c59988870fba06ec2fb85d100b20574425405380a62cf45ca82eb1651007e0a08b331706090c5b9401383f623cc3ee9331020e493c251824300a607ac58c401183f62d84000c0010022058409d40118002016406887dd0022004c0dd92d91106493c00f812103920304089865f0202388402c87dd0022004c0dd952f00b2046c4a4925b2d1e390208dc17f1c8224a41218d3e820304840b3839b24e216b495f8265035503063f484fa803f000410f80590022493c00080d103d6007ca978208803f07ac02c8011249e1f7400981bb0ba2014c00f8cad18b22334a978ca8803f07ac02c801125b2014c00f8cc318ba1d14a978cbe803f0164008952f00b217443ee8011002606ec2fb861711ee495400f81eb00a6030414a810119a624a46e4410183d601642e887dd0022004c0dd85f70c2e23dc92a8053003e030464d88fd105e23e492d864b0daa234c178935d0e1a1d5c3c186a50a0e0a7c1548734800303445fa80590fba004400981bb0bee174402992d9249e04044538205041a07ac292800082030164008924f25b21f7400981bb101a072427c81008003007c30b800111ee49546d34101803e37a2068c05903f60344080811b13b6079c5ff411b81a20404308811b0fe20d24995411b81a20164008952f01a22fd4080c10103ee040402c80112a5e37c2080c10100390346068811b184607b40fbc1fb170907b62fc805900224b6492780130efa025c0f6821f118a185c47b81f724aa0c346bb41f780b223346b241ed80b200440098097249e4b643be8e0903ee04844668d4c823707ec06881ed04722bdc45f811b04ea1544215822484eb07ac02c801100262e9c37f89d1119908e60f682390ff24be20f6c0d117ea07ec5b08b6d02264acc04f95b303d617e402c801125b2048c92780130156234404b81ed02422f3c02c8def119a35120f6cbcf00b2014c64581ed0c2e23dc92a8da707460092090c059114e0042068c0531cae07ac0fd80530242034458088bf175d048609081eb03f6014c11c87f9163108e602c9561002107f61798d3083e30c0c1cc96608003229c138840b036607c4634812f072a51ec00081fc843f01642c4801083e30bfc28241e7aa5e00420dfc1670d5d04d6757813482ff014c721416180b206fc008414180a62e1a090c0531be5042e1738bf4820301641c5801080a701643088101024208e402981411406042c1138c9b0ea105060b08101102104860b087d700b208e40298121036a183421d81c927a651943509283115a1944009817f075e1e3c10f41218472))))) (q (q (q (ReplayFast.packedGroup 6 0x203c6f74025876e0092023c04700b901ce73b84db129101c66f987ad012a373403882f903f901c61c181e901a101760f48c7c809f011c0f48c84808f07a41118070804b257c04586c3025a048c0d580250306194441d402580e601d44764017803e00a42db8017026202b44af80a6802f007c00b89130c42254c47a924f005216e41d180190862544cace85e70aea22dc1169269008e009c9b9913f04ee044c1e581d706f2071c012804f02ca1aec3de84870a321b4c04780b100ba204c060c81703d23342058c06101060254057c1e9026d02560f48cd4811f01740478df1101e0a346fb408f9c160a346fc405d81060182027c2530c79009616d804f04c5005e00f83a30032547400b83a3045a022c48486c30c79005e103884d110602ac00b8024808f22dc058401f8002365c00c959f000200640238013003e204c0f48e51000202645018cb2803f000404a8013008e0fd400c805900ba06a437b928b003e3204624838305e60ae404783f7197a1e0c6678131284216dc70e405d800202bc0f480c101a601746e28e3b1a2a0bcc038405d80020fd42ed805d19e634b4075878503c2348a069c001190231246538a2d199d030650180f6815f00041fa88a7042e07a46678c81194e176c07592d92d91017600096a300b9025600c819d0045023e1fa844b0576167c196405d85e61b6c05283c12ad9015e1db85d880a7579c29c40478002393c00c8053008e016410c86b30e11014e0008019068a026200fc1e90025006600c801f1aaa34cc00f8d5500325674029805d0d561884a8f856501aa015cb318c6d018e041c6cc405d803e179c750801f1aaa006402e806f83d231b202ecd551afd015e00f959d1aaa00646ce4053803e355400c80531b36179c6aa92e711521a3402b4053803e355400c80530fda366a029c01f2b3a179c6aa801900ba102c42680af249a01bc20585e703661f5477f952d0536014a02ec05d0bfa007c6aa801900de56742f38d5516da4acca9686d30536023c0258311012a03040f48c72815f0e8c2f38d55040e05ac0d5806906fa1edc206806f98ea07a46c3405d803e56746aa801918ee07a46c4401f8002006400f810f075e3434a46927f1ae6356c2d685cb00ba318493886dd015e52946a08d4919be35d43d18fab07de1b6c2fe881305821fea02ec00103d235246df8098803f007c6df8058803f0174011801f075e523464d80af24fe16b42e594a501a6004c03787832aaa3b52037c3ef05da01bc409812101d7573c3f240d380023434727401f8032007a02ec05d013f1004a88405d8032008c93885ad24fe007a011c0011271007e0008d968033006401780011ac20004011805d05da007c0698813013d034e00080d31ca101be0008e3b28e634b2011c00101a60174176801f003249c42d685f501d6008c2d5806f0f4250ac0008e3f0002105c15c8ec9126e24fc92a88772aca34b409a865e80df49c42d683a32b56059c219806e8047000400c801f00ba034c07595ab02ce154c9538023022604cca15865e8267000471f40eba4e216b4ad596b10746059c37196eb0c75034e000805d003e006419387d701a64f8c9e994650c1a10ec9a0814b018650143868997254e1e840758e3f00020bb420b8785026609bcaf087870b323712099c0011a3504860008dc5114a33ca02ec00100ba0062037c1bf06f601bc1e593b9273501762ef8dec803f006401780011ac2006401780010032007c72780190be6103c02c835f07163ed4ad580010716346c02e8dc6813f01c46e3401f8002393c45f80128033006400f8121013e04ecace93c50052188406a85b70a6a029c41981331026050462e8c572ba63162099ccc3193e26a40998cac82830064090813b013e188429a81411942229462141418032007c090813b2b3a027c9e280290b6e188429a80a705da055c2f3840b040e4934089814082af01c41958cc2828349ac32f8c7e8277048407b413582260cbc43c81c281ef0004659409f8242007c21f80190fba0c9c09a813101ee56749b992d908e204dc04f8861062204ec6338c63187601c436b8c53074602b40d682890e0e00f427983c08277567409b92d90276334c6258071114a320c0568ca88277567409b92d907ea32e4038931d1292254445a892712ee05040568c3c81ef0004098843f07ea4dec6308ccb05da207496c92a718920c4404f826f0dae584407b83331dde09fa09ac121003e006402c959d026e04d462d4137903a204c6694135803e0bb400c812100b25674238843f07ea04d44938137070204ec18880d50eda035c7b190cd0e5609fc62141418282055c65488a51895055e98e8243129225dc6204141989e2294656413b840e493c9348c8318f6090c6434135915e22c492a925b1d92330c98e8cbe815b04c49b983a3015904860f4801e81a30ae466140b1a4d202c200fc0190fba0c9c2ba801f01a20484200850b2b3a402ca8f8621076a1d9c152412181a2007c9e280290c4216dc29a80a70a6a20cc06a89431bd23774099836481a3007cb318012815b044422f81a6803f007c02c80ad1ac653f4089959d0a1600646b3880f0cbe3572056cd45003f016400f80ad2b3a0344014808701aa1cac3b690f481a354acace8401003200a41da95390bea021c209876d19720f9c407894923de3fac1898c42815b) (ReplayFast.packedGroup 6 0x51220a4c1fb143104e63b096e70eb654b40ff41338eb61f74397946b00e104c63c8899c825b1e4c1c289cb1d4e193c3104121890a2274241411b85465022039c5e726e64934761806503b101b69e9806d28c901c60398121023601c4000813106be04b2098c0011c5a07cc09940f581ea07cc09c407180e6046c03881311b7e089a098cdbf039d01c608d807100e5041e09881f3020d01c60a4801303e6073c038414988060c3c95040d98292077c06c412180e6061410a811b0fe2061400e40a5917a02940904215acc601ca106c7f124e2089a104c7f105a6089a0e2c2050001070e51581c3038a40a2103c15102a631f20d3c1a713f6370a102c143032507fe00981f300e107f600883610e31029605280a1020d05de13e817683f709f445e80a11805046608c899883ef061c88c411987be013474241159b32045408c41e7a23e079c89441f5874a0d320f6cf49214107ae8dd85732365079e253911a83c3219430e41d78a4214b471241d3917a119a091c1f90fe2048c00041cf9a1a00920e4c0a50db64cec44a41c5895640d20e1c4b7136107060ce8e24837f47940c7915a836316bca4941a793f6053c65241a3826e33420cece290e1e355a0c0c281050e353a09dc4992a1e1a6431241199b32046461540cb8a02032a09ac3ad0f9904a6505893282475744094410f901e126a080c0f503be04ea07dc12303be043a074c13503be041a041c30302020c0c04187ed01d2316a041c08306063592074c30301063594184830f01d2100ca8883c7006219bc382864501fa179444994f90f761dca074c30303be22a45e54099878e1b9c018866f08060acc343408386060c2466d81a30106203c36b87dd06120c3c18180e903a2181c48096bd085a5744a0288731e5e02642cd94d91ea60cdca0c83290476128431a844d0442215421f819d210641bc848906321563b34198886b178a22840f7839081335af45ea8d371ba6067404c8d6a81d3068c041880f060603a44ac8d6681d30c0c0d18083101e03a46b386d7030206740d48c5d1736026462840e9ab3a359a041c1a30dae1f74184830f06060b9404181a701aa06c420094e52b3a179ca8880d701d2440488187070a1243bc39c90fd04be03ec80040e981ae0fe436b87dd135203a409388cb1a7a175c3f3893724aa39dca7c81ba81d30fe436b951b2492355c28480e9245906c60d38c5b0353077c5e541a78fba181c48096bd085a5014b5888730c56069c7f88706834f1b5c8569137037a2f2a041c1a3061e0c0c17283f90dae0ecca788dd30c0a188428d80830f061f8c0d38d668107020ca3b8d50834f24dc49f9255105e1d4c3ab81270d4a593473e41a386060c3c6b1419d814a02845e4859717a9065e8999161031647a20bfc197229105de44480a1183105d65db86d7182d05ce4e28c410dae32aa0b8c9eb195105965df89d91829058e0a8815319050586008861d0c06025a0aec30f00b1055e2668e9680030004153414b800238e20a4c001186d050600088228277000465e4139800237d209ac001194d04ce0008b64826300046f0412d80022bea091c001189104860008d148227000467e410f80022ef2083c001182503d60008c2881d700045c040d980023332069c5e10c064f3c2a38e850ada0d0427a87c681a3179c93f80248197199c46140c1992e203c64a40b19bfe203c6fe40ad8bca1862055c0ab015902be2f2840c815b10e4a6c40ab88863632053c3d1037d027600080172a563494009409986720eea04ac001077d023e0008846802f005c00883ab0ef604bc04b831d1936220c055863b067a01fc0d1407380023932038c001183d01be37988b91372256ca1f40258022025c51880011bda004404b8a310022025c012804785a60362012c0170022025c06c805b008e11140bb807100de009408d4071802e004404b80712b520362038c0010de20d7c04c406f80020b5202ec5032989013e318804f243a12cc8fd404f896e30b2023c0011fbd007e0008e108033102c33e863b0555005e00880971462000400880970032220c205801701321a2c4c180ab003d005e1db80010022025c00c8017110609c420581c502e2011c05586e3038223240cd80990602260cb5d80f50ec6006a023c33d004e05d42c981ab092e127200bc16316da4acc2c98123002e18ea00cc3b70031009600080468033004404b8019004a00bc02c868b2b4e0f54ad496b108165bb431d830b0561011e6b08d971c7e0cac6e3402591060354139801f876e004404b833d02e211840d540198022025c40380d50022025c4418273067a164c46482930816493400c806b1106004404b827303a5006609681230139005e2f98497081900460008011002e355464d948d003e0ebc00c812f080e06b404c93df0481007e1d7831f09dd004600080171aaa326c09c80ab0022026200bc0192b3e007c00b85e7004a3a8403740259afe005e00c959f003e567400c8575002e00940238305076e1afc02b96530eea240a023c017004a00641d18305045a1afcb298056804b007c00b8019045e081a00bc01f2b3a179c00b8ea1005218842db8025249e254c039805d00e2013c4098046809f03040274071812a02bc03840738bce04c40a492a680bb37cc6f88db100ba01ca012c01f2a3a032c00f80172a3a00642ba802480bb)) (q (ReplayFast.packedGroup 6 0x8e211ec7ed170a016c57b8b830dae08f4459880f03d508f602d8af701422e0c3f68b850dae0fec49f88772ae62ccc18186228477016c2e1423982fa1b3421686071f0d050600086ff249e05045c381252a02035c11c932d101e1a2211cc97f01aa440c506932c846b13d42b341eb82822e1a0b7c23d11de2d9a0a0c0eb0b2e0002059c2fd01650496000924f271d02ce1d08713024a08b40b780b304d61ad437540f7a37646b40d791b2804b0f24a074023861602f2009c5370a66004cb3186c10fe2005e045870b076e1f340d584a1133d004e29b96630026005c29b85332cc603dc0118024802f598c00b409d940a0504478890a802f14dc04e80172759027629b87f10a6e02720ccc1eb03320bdc58e42338e764892117d0db21c206bc8784227a1b6007c0d890f110c64382112d0a1012f42240d7908e8023004404b40498092140c9c641f3802e0094a46802283d307a40f940b784ee09c405b421f843e37a2111d233035e480a07cc0f901e63fd2047c5e10a8e54c404785c8843f026c6ee421b8c064bea09fc6330939044e643880f1909006601f810500ce066c00c813e8163086c05888170225086e731889f1c0108665068b8282c3179c0b0421783de078c5d14215a2ae452c00f900c841b53e42d788c929de018a105c6030c42187426194a88413180c6c5858e83fb1784b4f41e983d2077c5fa41f3991a07cc5d2401f896a007a0fdc52d003d07d6259801e83db12c400f41e1895e007a0ebc4ad003d0726255801e836312a400f41af894e007a0c0c4a5003d05e6247801e82ef123400f4171896e007a0b3c88902ed046e341811a82b30ff40fa40cb8ebe032a094d4c5025104ee023813a80f3171c03c41258c8a04920a5c58504f104be26581668247511470a804e8227227c72f40fb8cd618b2040c4e5278d01c64d58234808f011c9578a0101021ec4ac094f90c4201c44648075250a4bc43e29527278a1802023c3dd008d03de0fc8000808f25bc584804701f50206040896f0226082478485f1002607a40fc800103fa03da089c08112de1824104812f161210ec0918012820f4f9c2a3858c8203493c18840818c121ec43d983dd02020d1c36181070c3206c413d8080820f1ec40808347035e1b0c7f9853a82033fcc3d882e107a60f241d68135069a09640c840fb92de004a07ac7ab0a9903a62f182af13ee145a06cc1b70bc61724303936c814b07e40c0407b820a1b0c03d819b07660254b2289ed0b5101ee03d80a509a6070c2988472814b041425080750f9a0ed41ce83a9012a05e46e9814280f71f3c1da839d075201ec04ad6bd1462027c0be407b828616d42f0856e80e3180c0f0406180f6007a02dc0010c4214d45c18a311446539400086210a120f1c5c2880f249e2c8436b96bd161a016c1ac809702fa05648b2405b813e2d4a02cc17302e1008e01183a702ba115a011c0590046059c00881bb193656a402d855280b307fc0388167074e025441880e900c20ba413780d92bc21e0caf38058812b0ff483380fa80e30e3c1d7811302ce052c397801f014a02f41a9809500e2041c07a852108da14e48434071a53e03a40308101039201c204ac3530226029405e816703ae007c08380f5012a148423686db210e226484541d78226059c00f8083054203a408081c901b1052e00f80a5017a1c1c0a5854103ae425a089cbb901f607cc418811283d706645b3417782ee3462029c87d00a506460d68193000105fe273819102fd04c60d28130831b456c0c6903883cf049c0a88638809f013c26b801e8323062c0c89004839f25f49aa41c389aa070c00f41a19ad2007a0b3c7dd00e21cbc02c409b88da007a047c09b0fed01860418c35011d007e00f80611bb104f61ce87b90273269c3e64061acc604b43108c0700c104b6b318058803f007c1b28607005207cc6024117803a2482037c2531d65014e45e8bda803b00741db87dd0e5e014c03885e52a86132caa394f90c42045c3ba87cd0d3e01bc3b2821a80df04e43ee872f00e204b403781170f9e1e4424085e529f21f34a8787ed2a8654b41e3813d0f3207a40a4c8bd1bb904f605e81ed06c9045e3ee872f00e2179430e85b90c42045c35b86b30ec6029e2f280a680df04e43ee872f00e238bc29a806f1769029ea3592c50f160f3437e401dacc6007405341398fba1cbc9e28070826722f460780a11a2104c63ae8000814f4e3c3ee872f0fda01c2029c0530dda1b8409880a70bca014c3b186b30416524c19140a793ba029c10c86b3003a00441f08718814f089c02987f107461b84376843302ce029c4c582330415014e09c811700a61be4a5a83cb07920f34a58814880a72774a9681a1258a179409980530f221afc09e87f0834304cc09c80530f220f2c1e481498742017c1e8958a80a7045c35f87692a5a51ac74c87f10746014a099c1332a5a17942d689dd041904ce08b952d258a4b9c1e686d10b72083408b92c5079a04ca09cc78b064616bc3f541338da216e430e413187a20b0a08bc7dd0e5e01c4310875b2a5a1f74397813900e214d4aa18537034205242f2838502661e4424083c7026223043af8761039e35a40f5869b2ca60edc000814303ce22f408b8b90827304cc3c8875b2a5a0e143af87610272179429a95430a6e06842408149039e03cc0f541cfa9f2) (q (ReplayFast.packedGroup 6 0x3312058c0c1016104666f78df10dae33e2060ca0902a20302089c87305dd040e188804b054903ee07d80710e5626a440780d70022040c92040fbaa0603ea081c1270e1e06a207dc8cb195d038e0a88112801b00b4071800d03ae487a006c00d005a09c490640e3801a00b4138902e805b0034135800d005a092a05cc00105662822016d4bb005a40da02ec2d7057e0aba016c0ed2145008607d8190801b003423582651c2a1a4c9e8886300420b7c15582a70171003602e922f23fa003402e802d1f8a3854431800b02ea2d5a006c05d005a06e47e2800d240e1a4c9e890dd01c6090c8fb40e38a761d9c07191ae801b266c16181030242003400592ed0cf618cc2408561023100b67eb8f8d0cd600b20dcc05d204a4104335869304c606e424242638cd63a1c7e28e1510c6002c2438175843613d4151405d80ba40da0b8d06502e21a74a87810325da002c0904171854e13d413c405d80ba098a081c275264d01760b8921f00ba266c3ec850321e6036c851405d82e2487c7e38fc50586017416085470b9213d40ba8485001a002c33d405d92c24fa48cb805d21460b0c2ba8fc71f8a0a9c27a85c90b02160c91d915906ce010443588450206036c89590f3009a0a7c9e842638d4a098a111c223242d0d6e3c5830c838f06540c7911f038e453a1a9c54702110d0e913903f03ae486216cc2c1054e5312136cf5912e9099e133878904d90af61a882d90686078487882bd24610d0e7fd82bd20710b6690982bd21c10a06240862d090a04c40c882d90685007e81f9235003e48120eed205050240fa068c0d11849059602c81dd02c90d468dd901b03c246ca1a7c4e526a90d26025831101ed0a1614291d4854b0a948dd4347a29e452c0d79156868b07bc0fc8bc686870e844be433f866e0a8c4cd4337a636120432984830c6606e40e1427b85860b044da41f584f607d481181812051077e0ef81268637512c0d642bf854e12020fac27b03ae07d48f84285a3c206bc8e841fda17e084a09fd17d23ca5244896407f85860cec03f808b010a1214241813f03f901fe03f808b02d20832068c70f179501fe068833700fe07a2068c33701a201fe1db80470636022c03f82c300520b5c6df951f0612020c16f87cd048a0a9c3da833f27a24a142c5870706860a148cf90f9057e491a1a1c0bd0e0e0d0c1a2879902ce1c3c1a390ff039a458a1a3c1df02c90d1682590a5057e1cc48374343817a4d9c71288bd0136412c85282bf20d10d068ca9231057e43c219fc08b05860c5c6df8eaf06121c1c1428286867b0b0c19dc2a7055d0ce6045853a866f1afc158808b05be0a56153853a8237197408d420b84160a52199d11f223606bc894411b8e7e046a198c1af24690cb60638d56841720744078de683db151c19241c983da47d48f881c923f507b60f6920b035e48720f6c18103da483a0fec32b0a8e066c0fe412d841604b20b0c16102590836106812c84130824096432b9ef204b2194ccf10259018e031812c83fb07f40964325a8ce04b210dc21b0259023e047812c86472554096407b80f604b204ac0950259036606c812c81d303a409640bb817604b218fd54b02590486090812c82330464096407380e604b2053c0a7025904ee09d812c81330264096431da78604b2056c0ad02590c6ea93812c815702ac09640d381a604b2057c0af02590346068812c805300a409643198d8a04b218bc96502590c5630d812c86272414096430da8d604b2183cea102590c063d9812c85ff1f6c0964087810e04b217dc91302590bde41d812c805f00bc09642f5a9fa04b20e8c1d1025900c6018812c85e727dc09642f19d4e04b2177c90102590bb65da812c85d7374c09642e9878e04b2173d13f02590b96a72812c85c34f7409642dfa9f204b216cd58102590b5ea78812c85ab547409642d3aa2604b2167d44d02590b369b9812c83b3076409642c9a78a04b2162c59b02590b0e301812c8583178409642bb8c0a04b215cc60702590ace29a812c8563188409642af8c3a04b2156c61902590aae2f3812c8553179409642a78bc604b2152d1ad003e406a151d3cf02590a7e31984868537551c096426f825a16ec2d9861c83e707bc0b241a383c603020d0ca31025904deace812c818304dc0608c98826f04dc13781a282bb134c0d0412d825a07ca089c1530226058a02dc09f053e057414d805b2b3a0c3cb5e817d0606078c1d980d7024e06fa14fca3102b90a6e0b0815c8533078c09342959bca205c71e4293a016115c1228376852313f4976428d873a0ff43cd831b24a21f3c129834e802f1b0c00b42898d9a5224311423ba3d6474c0d791d683ff06bc11d41f383fe07cc9d6417b81725a640bd4287a3fa48bc0d79210850b05940ef8058850306c490c427f804a51a213dd1f5205a06c490542798b02543a13bc171031109d6316856702eb18cc0ba801525d90626894818922ad09c6138903684e71284965837884e3075c908426f902e3352135d22f2422078481b4265a06e098e8fe801f245d092e81b91fd03624842121c1f523f905d631a847d09bd05960b28bb90db205d2120d23502e2489a11ed205244e07d481f423ba296063c8e842398f7219b209cc5ad0b5e04e2075c001047203ac338823a847303ac11c81d1047508e6075823b047a2c841ff95112a02) (ReplayFast.packedGroup 6 0x47ec0bc8177007245e4197836f10b2217442f8729107a210c122919501364e0c496942d0446455c1ac8067039e004404280052142009c0af81e8804f0adc0138183012651949f783408137483c7669194807309440ae4007820a03fc08881130b8245d2002c039002606f408f811d01360014003822908d202a2089c15d04a203da088c1af01fe04140ae80f704a245cc0d28447292104160ae80f704b603ec14240ffa23606bc88f40dd82ba03dc00d80eb04b60a1406e80fb832a0cca06ec0f702ba006c12d828501d618bc0e8818f22ae07fc0e340cfa23a06bc89a40a182a2054c61e80a1173d00c638c80310375025608a8b8281170cb4650407f9eb2505202dc2b100b6004c7138e25103a377202dce2700b6004c712880f1c5101b69288429072e091c11c405b8036000402d806d042d01be38380bd02e61e6482d406d808e0c04162801b03a20bbc036828880b7004c02d813702e9016e017801302c20004712802900b60a2c2008095013e068422a81a70856021c0ec819d01aa42e202bc2b906fd008600d816100420c1c0f440218562022c02b829480370ac400d966700420ec4201845308560354a8f807f00220ba44e68a2104be022ca2280dc8037008404580ff054e0c1c02b810500de006c4a2807f00425114a8f801102260a74067822f03be07640d2921a819f04141d886750f9d02de3db87cc8037006c03f8021020a03fca2282a700de547c0088057019e0c1c08980dd045e00f412281230d2e02dc0ef81d9248102de21580b705c5033ea8f80210086121c06783232a3e041403783032a3e044c2aa807f00220ec421f8057030a035c07d87cf0ad204440ef813e8223035c0ef90fa8037041407f82a7004201fc037951f07620c1c0899437055e27cc09a85b7003604441498067033615f41928931285d04d61ea83cd2a71048e1d887cc82270c0c06a4105aa3e097c01040ff80ae14ea06ec22f01ba0892037c02100ae0a6c153833880430ed4037802100fe075a067c679297e048c184822080df0ed409a4021aa3e01bc0ea8021073610a4a9c83cb048e0de2037c1d500420bfc1da951f06120c0c0ab83b5035606b4082807f0022547c1588057064615940c1941f1af603fa010d51f00fe004402b802100de10a4169839b17d206b40d5810502d61ef4180807b05e207743158303019e07641138ffa80df008403f8011076a1ef417881ad03560414037830309fa051c0898182804301fc158801100ae52ec33584c7076a0084181805d0646035415d808701ff03fc0efc1df01a107560ea84c105610756349807f093e083a03fc07f03a907664d48071101e1caa0eac3b5067a06ac0d68057056201ec29d40d181a230820abd51f0562015c29d8157026b06b403d81aa82470b044ca82ae822f07bc0f18ba481eb0b24009812303a902ee164801300ae0b0c15180bb00020cdc0d481d501ea0764072849d29de18cc09a811683b3004c02b8863098a52dc13641d58592004c35f81c8836b3854a22950f2892404c483897504ee07b20a4c013056104be097814282730c5c0dd41318e0e07cc851408f8852494a039c3d508a1007629d80138026015c159800100c2007401781f8804701cc01f862f21360b3a00ec01300ae023c3b3830f003a096c12883050616171402b8013056626240fc82b900020abc0ea82e103b20b04033862f07a610cc329808d069a25f409c94ef044a0a140a4838900a5007615981310046007471380a31845008e1598023011d04c6098808f061e015c15992d7000104c615981f9011e40fc40982830262008e0118ff482630c2c0b34129825222f40508c16825322f468b408facc6015c15980010026023c09493e9142a1f640fd886f068904a6009805705661afc0fc82b905ae04c40ae8351298a03e2047c6bf03f20ae402b82b300260b5c047812902632624329822501e603da094d6630d7e023c0fc82b905ae0b7c159801302ba0d4481f82d902523fd42248148811f07e415c82d7062e004c07a81fb011e259c3b59423026a0a3a047c26f03f20ae40da82b30026015c167837f104e25e42e28873011e1644084813083f707e415c80130cc2354c94241f9acc607e402b82b30a1a00020fcc0570566078c00041c384f6194a072c04f067e070a058ca0901620184806836d01c907b69f490132072403c80a9035201a40f432d873702c503d631f899101e905d61058e2480af0b2435f805702ea0edc0ebc7cd0f9e543c18d815c82eb0edc15882b30f9e05d4021954082eb015ca22828502ea111c0dcd219034b0cc490241758562015ca22957b00220acc0ba82eb034a2fd46ee81b9014603dc0118224834b015c15894450566087c8f8417580ae55ec0ba419f83ea013c0d58075268905b60f6832b0c5e057202bc2c305ae02ec164816d0396015a0b6c19f05920b7c0b681a5035505b635f819f02ba0b240b681d6833f0b0c01482c9041a05a40cf957b03d1075e97694230c7e18cc09c83af022d06e624580f301ce08bc18c8224834b0ebc161802905ae082419481a50f6a0a420d4c51b056106460fd8b8282eb00440f441638cfe1aa49b78040814b029410c81ea81730acc9c78953249e0c4402580b901aa433c8e7829912fd02e60d180b8829f097c1268a1d05b9049e0f781f917e904860b18dd1029e)))) (q (q (ReplayFast.packedGroup 6 0xb3c0f28c62806f004c015400d830a004c005800702ba00540068087005a0a6c1a2812b006a0a02016c2ab068900ae14d80d6803f14044d6400d830a004c1a28137005e02e416a400b800e00dc00683b70766007c00587d9002604ec80994452892040c16780a5031a0492005c03707660edc00687d90026001c25f804f0a02140c809849928924bbca8786330016121c1c2802b141201840f6824f1a55007e02a83b7003e12fc1d9800d002600dc003849928924bbca878a150c66002c3e2824f090e1e4c0168a0880ab00dc809802a809f0074006401f806e0ecc1d083b7001a001c3ec80130276404ca22853b003e004c167938f12a628240dd80e3042900b603081ec801b0edc003805d009e00dc034800d28921f64016850f02920644b17402d8ed22e0c0c8907e801b01a401b800700ba013c00692ef0016554c02a950f054e0c5401682ad0f8a0ae4a258793036a093c1d980b080ab00dc24c863f2a1e5124003805d009e1bec3e2824f289606d2006c03700ba0034003804f00ee404ca87805528961f1202ac97500aa09dc3a08655207a40540b1900c80d3001c072805d806e511202ac1892069001e1db8007006f0ac419e801c800f097435f83a104ae0eb41d982610f861f0438c8e1500ba01a40be938f005601f402a956f0e8e1cf43a78007001a08cc8ad80cb006d01a613086bf1c2a0ae4034833b0a7501a618e82ad03ea0a9c19b40638676000202ecd9917060184447903b201e05f44be8335005e4f1c8024057a9fe076487a405180360264000404186a6018a01dc02b09860ac2015c03f00760104015802100020a9c15781b90586511201fc03b05620104015915f030a014412d803f030a015c0358ec3030e4454079905480af061c0679120807f00fc3ef8003058609ec014807e80a3061401d82b1008200ac8af804d007e1f7c0c7823a809b01448af403b8056457c01d804d04c201460c781f6809b0ac4009802b0042097c130845700020a9c15791c5057205040cc403b80560084026826104be00fc158909b00260b3c22b814100750136015802104c2097c01f909b22be063c8d580e721ad0106158802b004200ac021909b011a12fc00982cf05aa0a9c28182af05760b0c020938f00120b9c12f83c9079a3e9c04380b880830b94018c11701d500ae015802d868608f40168241207d00b670a82c305460ab4153931a80573f4c8af802b003e3f4481f923503c248640189245003a13d4280850327d200b4853919d0082219c979821101b6460487b82f304361f62018d03f03c248647e88fd302e100ae02b848b03ba00ac48395c1289601345ab832b006201443e092448057015c24581dd2976457c02e806900a249143de8749248600ac8c08253221100ae81f90a700564c2c1ae83cf2211017633582c300b901a638c8065803603aa02bc05700164bc490c405780ae52ec032902b01da424a032d45716ae13d4a5d8fd329563854746821a80af004c29d81dd054e0b7c70a40518aee457a01cc0390006098412f84568073000c12c825f069e1c6401c805100ab00049c7807d033205bc20580b50c15014601c81eb0fea000c35a805104be1eec0a092a90332053c05291be80a3000c126826104be0d3c1be83770f7a0c7cb3880390282282401dc199238900e61a78003049a0964130871900720c041be837700a21ef418f80c1240a46048f39219233a490c01d864680a30d641be914f2296452489e91430f7a00ec9fb83e322b900e638c8003049a0964130825f02fa00e48a7914b228a44f48a1818102ee00ec332915100a2219c9798055294e02fc8ac905904fa1424b6640519d9a3b3c15b80c480731c644f7800722d6468c8d991ad230619941c4803b03f900de8a7900d0362452a01ac1b30a060b9c1668407046a0382019c1170b85009e81c8731206900567e18e8103c23e8a007cfc11f42078473f40098006003c3808491002a120c15382af0576002200ac043009a13943ae400f80060b0416a82af0a020aec2488009a71e54b492781a3247a04640f2850c800f05440a98c7905f20482002c2f90129000e00280030392004c003800901d60664000816f01660492004c00305a6039c0798009045e024c1124007800a057400181c900260084003400982ba039c92c822e800f03ac0cc81cf02de015c0924005800a05740c280fb050a0ccc0c3834700ce023400780f101f60e84142400582ba000c010941500ca039c1174003839203dc0ae80dd0e32096c142800504a20574010941500d218bc12d8285000e00240019409045606bc8c74009a29e06bc8a5400390ce4bcc0ae825b050a18bc0038021282a01941178069002a00fc0098009012e08741438027035e46248b98033000607340ad403382ba0084491827d03b6008c0c78490804f0574010941500d247c48c7811b2431002643392f3117621b40ae8021282a0194117806900a2024401391f1231e45d432c80350406084c0048327029a051401b8000804f0244434883f10ce4bcc0d7918922e6080c32d8033104a4d5c0aa827d01920adc1a4400782ba0084a0a8065045e01a40289179241e47ec8ab91950402199401d892d10ce21b445d92f3017e084c13e8327028a155423b84e100025b340a6822501220022002c1050392037438c815d01ee004c0039129241e) (ReplayFast.packedGroup 6 0x12844768ee900461f3c18480af12c60a5c39a400f8012001c00280170022030c17783130052022c00987cd003605f43da82c906ae035c45e80a3061202bc068800e8023002400987cd002e008c3e7800506260b2400880070052006c00c842d2cce0a8422b9405052e0c24098801503a607cc89b401986ae268c1b180d721ea03440e080a32095005e00b80050022008c096817e802f002400283130052005ca9480bc802f002400280110046004c3e6804d03a21dd416480070052005cb5392a3061254d406a897b07b6006406f801e802f00240118011009a0744009800506260b240038029004a50dc00b80fd05d1009600480050022008c0bf801306261f3c4c9804d059210fc3fa89fd00b61c1c01380250139009e8fd90a109d2065a012c0090046004402680290e7e22f485140238012004c3e687cf000a0c4c00880070052006c03d81431eb201140e8834b0ac64e74ac7826901060c2404485a902121ffc004807b03a2008c18982c90052006c01281bb0056412c01380a100b6457a015c00903a200a439580c7040e01ba013c8bd209500960048313059206a402380412c7600ec0ec80152091007e85b90b30316434a009c6c3000b004c004802905da0012009c2d500120cea008c0090036018a003c0090036001c3dc87cd0f921aec008800100a20c4c036813d020e1ddc3cf40118012001c3dc87cd2576041c00880070f721f3412f824d011d0046004801b0052001c0368204800f002403280130022001c189803f054e0ab417683010036009450e944503e200e406b8a2105d2007a012c00900ca004c0088007062600fc176830102fe008c22b830301ae035400fc1d921ea079c85b4007803e0524003401f801200a4b7480bc800f5ba4004801300220194014801f00461c1c00381652145001e003879880470024014801b2a0604ba003c1bb002a001a00fc009002600440328029009a0c5c00b4019a0a6045485087372149005e0dd8707002a428c02c815120b1005645e805a802700240328429060200a400d82ef06460bacb3382a108a6052409c81c507fe1b7c09881670252014c45e8133021e3892008c0650026064c0048015002e0c4c164801b06da004c18082b509921334b7492bb003251dc0db810d064202dc1ba8325002209440ac801f0faa0aa420180792671007e00480d70052006c0bd836d00ca007c0118467038244e2011c0d7117a0a64857401f81ae076414c90f4802b002400b8313063a005403392bb0d8651dc96784ce802b0024056831d002e0c4c164801b09ca1ae400a8075131a4b3200ac009015a00a400d817b002613940328015131e1224271805a802f006c1a7801680330c0c116827e802f01940098192802b10a435d87cf0f9a19d41b9827302b9004e004801b09ca00a4040828d26850046b7492512ca5003e03982c500ae4902004c00902920b0c032801b05720aec00782991a1e00ca007c2c30012019415c8011003605f40a4800f076606fa008c00900360ae404f8032801f002415c82c300ca045c004808708560aec95485bd0b760bd4200809f2b0a1154a70941a80130b0c0048011057207a2006c0210355002e17d80168013002415c8b4e80130ae4248400782a2457a002c2c9017603d4001931b03961f3a001c2b1076e00340028003000e0bdc9c7400780060014177801d054e0b7c01840038016001c001815d00260024172850305a900260058007000600540ae801d003e004c01a82c3001100160058007000605740068013000a006429d815d002a007c41c815d002a003c00fc2b90069003e0ae84f5002a003c009936d003e086c004401f82ba140c155927880330b94a8085032da100160058007000605740248015001e00341d983ad0742007428080050032008c1e683c90a0213d41d083ad0766004c3df830d08225a94074801f0156086c11f946d05b5008e0ae801d0a0213d41538049001e004c3e286752896008c37f80e90f8e034c15c800880473afc208823104ce029a00cc3cd075a0ecc005800705960bf4168841129621be41ad830d0d46017a002c00f002a00740ae84f500320b1c002401981de03643bc83550f8900160ae804901f20d42001c00d0016001c1db825b07660eb41d080050032426c02193db0412000a00cc007001600341db825b07660eb4124800504aa009400c8a2125d64e3c17385032d9900661db825b000e002c00180f7045e006404680670411006601e80df0449001600982f70046033484d941500860ccc00180f702da0014085400d801a0074153830701a90036009800d0032007401382a7076e002c003829b01ae0af41d98101271d009e0098019076e002c00382ef269e029406b9039242607849184019801a004c12d824910de14ec00982a700550036009800d00320edc12d81eb17060ecc3fa816f01ae284c8df4019801a004c005800702ba0edc0f5800117061fd428085031a561594509826b214a009c06d90f4801b0ecc0098007001a095412d83a1003200b401b8a21009e140c00f8237009633848dd873f2379013e0c280430386121433a87c505361b2a01bc00b000e0b7c0014019801a002c003801905820a9c32981b88033001c005800d075a096c12a8013006e013c001834904120d1400c8910809f061400980431442023439a80671a96)) (q (ReplayFast.packedGroup 2 0x1e0b4800c800b0ecc00482d72ca2002400987cd002e001c00284a102960c4c1648029003624bc00888ed01860bbc774835702fa268c0db87b50116003c00a80190faa0aa420184ec80331cac0ec80710e0e156a00ac00900261f3400b801b000e001400880c305de05f43da82c906ae035c395892f0626) (q (ReplayFast.packedGroup 1 0x60108001001600240c2833b000d00061db802f0012000c189800f00010046017800f800a049a006c16103d1001e0048001003a001c18e8337033d) (ReplayFast.packedGroup 0 0x500020034002913a80030004008800900c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32002 : (runProg 6 (evenMask 217) (s32002,get4 s32002 0) p32002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3254,(R Z6747 u128 128),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4336,(R (R Z7751 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5147,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z5742,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z176,Z3540,Z6984,Z176⟩,⟨Z1102,Z4540,Z1102,Z1102⟩,⟨Z1759,Z5253,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3763,(R Z7166 u128 128),(R u8 Z376 8)⟩,⟨Z1231,Z4920,Z1231,Z1231⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,⟨Z2781,Z6244,Z2781,Z2781⟩⟩,⟨⟨Z563,Z4106,(R (R (R Z7551 u44 44) u108 108) u128 128),Z563⟩,⟨Z1413,(R (R Z5031 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2229,Z5601,Z2229,Z2229⟩,⟨Z2942,(R (R Z6541 u44 44) u108 108),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3284,(R (R Z6832 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z934,Z4384,(R (R Z7799 u44 44) u108 108),Z934⟩,⟨(R u29 Z1566 29),(R (R Z5168 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z5789 u39 39) u103 103),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z261 8),Z3585,(R (R Z7016 u44 44) u108 108),(R u8 Z261 8)⟩,⟨Z1134,Z4615,Z1134,Z1134⟩,⟨(R Z1817 u103 103),(R (R Z5277 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6062,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,Z3829,(R Z7264 u128 128),Z485⟩,⟨(R u93 Z1292 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2043 8),(R (R Z5487 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,Z6378,Z2831,Z2831⟩⟩,⟨⟨Z605,Z4148,Z7635,Z605⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5062,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2302 45),Z5642,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R (R Z6574 u44 44) u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z6869,(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),(R (R Z4438 u39 39) u103 103),(R (R (R Z7829 u44 44) u108 108) u128 128),(R u84 Z1018 84)⟩,⟨(R u16 Z1616 16),Z5213,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2513 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3642,Z7102,(R Z299 u72 72)⟩,⟨Z1169,Z4651,Z1169,Z1169⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z6096,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z507,Z3878,Z7324,Z507⟩,⟨Z1345,Z4980,Z1345,Z1345⟩,⟨(R Z2082 u72 72),Z5527,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z6434,Z2852,Z2852⟩⟩,⟨⟨(R Z718 u80 80),Z4194,(R (R Z7670 u44 44) u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5100,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z5671,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),(R (R Z6630 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R Z6952 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z1035 84),Z4511,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5230,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z5859,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,(R (R Z7138 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1199,Z4718,Z1199,Z1199⟩,⟨Z1924,Z5427,Z1924,Z1924⟩,⟨Z2762,Z6153,Z2762,Z2762⟩⟩,⟨⟨Z541,Z4062,Z7383,Z541⟩,⟨Z1370,(R (R Z5004 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2170,(R (R Z5561 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2876,Z6474,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z781 16),Z4234,(R (R Z7712 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1497 93),Z5122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3179,Z6676,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u128 128),Z6768,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4351,(R Z7758 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5153,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z5748,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3547,(R (R Z6994 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1114,Z4550,Z1114,Z1114⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6016,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,Z7203,(R u65 Z441 65)⟩,⟨(R u84 Z1238 84),Z4926,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1966,Z5467,Z1966,Z1966⟩,⟨Z2785,(R (R Z6266 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨Z567,Z4119,(R (R Z7590 u44 44) u108 108),Z567⟩,⟨Z1425,Z5038,Z1425,Z1425⟩,⟨Z2234,Z5607,Z2234,Z2234⟩,⟨(R Z2970 u60 60),Z6548,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R (R Z6849 u44 44) u108 108),Z35⟩,⟨(R Z959 u20 20),(R (R Z4392 u39 39) u103 103),(R Z7807 u128 128),(R Z959 u20 20)⟩,⟨(R u93 Z1580 93),Z5173,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z272,Z3595,Z7022,Z272⟩,⟨Z1140,(R (R Z4627 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1822,Z5281,Z1822,Z1822⟩,⟨(R (R Z2650 u20 20) u60 60),Z6072,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3850,(R (R Z7272 u44 44) u108 108),Z491⟩,⟨Z1309,Z4965,Z1309,Z1309⟩,⟨Z2047,Z5499,Z2047,Z2047⟩,⟨(R Z2837 u103 103),Z6402,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4159 u39 39) u103 103),Z7640,(R Z615 u108 108)⟩,⟨(R u124 Z1452 124),Z5068,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),Z5648,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3026 124),Z6584,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z6893,(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),Z4456,(R Z7845 u128 128),(R u84 Z1023 84)⟩,⟨(R u16 Z1626 16),Z5217,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2517 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3652,Z7112,(R Z326 u39 39)⟩,⟨Z1178,Z4667,Z1178,Z1178⟩,⟨Z1857,Z5302,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6118,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z511,Z3882,(R (R Z7346 u44 44) u108 108),Z511⟩,⟨Z1350,Z4986,Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5537,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,(R Z6448 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z722,Z4210,Z7678,Z722⟩,⟨(R u93 Z1484 93),Z5106,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z6640 u44 44) u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z6961,(R u65 Z117 65)⟩,⟨(R u84 Z1039 84),Z4519,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z5868,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3724,Z7148,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1204 8),Z4906,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨Z2769,(R Z6166 u128 128),Z2769,Z2769⟩⟩,⟨⟨Z545,Z4075,Z7501,Z545⟩,⟨Z1383,Z5010,Z1383,Z1383⟩,⟨Z2182,Z5567,Z2182,Z2182⟩,⟨(R Z2887 u128 128),Z6486,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4239,Z7718,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1501 29),Z5128,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,Z6696,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3267,(R Z6805 u128 128),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),Z4362,(R (R Z7777 u44 44) u108 108),(R Z906 u20 20)⟩,⟨Z1552,Z5159,Z1552,Z1552⟩,⟨Z2435,(R (R Z5763 u39 39) u103 103),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3568,Z7004,(R u1 Z195 1)⟩,⟨Z1119,Z4576,Z1119,Z1119⟩,⟨(R Z1788 u39 39),Z5262,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6030,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3811,Z7233,Z455⟩,⟨(R Z1251 u72 72),Z4931,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1970,Z5474,Z1970,Z1970⟩,⟨Z2805,Z6280,Z2805,Z2805⟩⟩,⟨⟨Z573,Z4130,(R (R Z7605 u44 44) u108 108),Z573⟩,⟨(R (R Z1439 u20 20) u60 60),Z5049,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),Z5619,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2983 124),Z6556,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z6860,(R u1 Z39 1)⟩,⟨(R u84 Z969 84),Z4408,(R (R Z7819 u44 44) u108 108),(R u84 Z969 84)⟩,⟨(R u93 Z1590 93),Z5181,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5802,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z291,Z3615,(R Z7035 u128 128),Z291⟩,⟨Z1145,(R (R Z4634 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1830,(R (R Z5286 u39 39) u103 103),Z1830,Z1830⟩,⟨(R (R Z2654 u20 20) u60 60),Z6080,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z498,Z3861,(R (R (R Z7277 u44 44) u108 108) u128 128),Z498⟩,⟨Z1322,Z4970,Z1322,Z1322⟩,⟨Z2067,Z5505,Z2067,Z2067⟩,⟨Z2841,Z6412,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,(R Z7651 u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1456 84),Z5088,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3031 124),(R Z6600 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z6909,Z88⟩,⟨(R u84 Z1027 84),Z4476,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1654 u128 128),Z5222,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3674,Z7120,(R (R Z348 u72 72) u103 103)⟩,⟨Z1184,Z4679,Z1184,Z1184⟩,⟨(R Z1866 u108 108),Z5308,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z6128,Z2731,Z2731⟩⟩,⟨⟨Z519,Z3886,(R (R Z7370 u44 44) u108 108),Z519⟩,⟨Z1356,Z4993,Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R (R Z5543 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2862,Z6456,Z2862,Z2862⟩⟩,⟨⟨Z768,Z4218,(R (R Z7690 u44 44) u108 108),Z768⟩,⟨(R u93 Z1488 93),Z5111,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R Z6970 u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z4526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1730,Z5242,Z1730,Z1730⟩,⟨(R u113 Z2554 113),Z5980,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3738,(R (R Z7152 u44 44) u108 108),(R u8 Z366 8)⟩,⟨(R u8 Z1211 8),Z4910,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1948,Z5444,Z1948,Z1948⟩,⟨Z2773,Z6186,Z2773,Z2773⟩⟩,⟨⟨Z551,Z4087,(R (R Z7515 u44 44) u108 108),Z551⟩,⟨Z1396,Z5019,Z1396,Z1396⟩,⟨(R Z2186 u108 108),Z5577,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2892 u128 128),(R (R Z6506 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u16 Z790 16),Z4250,(R (R Z7734 u44 44) u108 108),(R u16 Z790 16)⟩,⟨(R u29 Z1505 29),Z5138,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3208 u128 128),Z6719,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3274,Z6821,(R u65 Z26 65)⟩,⟨(R u84 Z922 84),Z4368,(R (R (R Z7781 u44 44) u108 108) u128 128),(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),Z5164,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5770,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z7012,(R u65 Z232 65)⟩,⟨Z1125,Z4595,Z1125,Z1125⟩,⟨(R Z1812 u103 103),Z5267,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3823,(R Z7247 u128 128),Z475⟩,⟨(R u29 Z1261 29),Z4936,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨Z2818,Z6358,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z582 16),Z4138,(R (R Z7614 u44 44) u108 108),(R u16 Z582 16)⟩,⟨(R u84 Z1444 84),Z5058,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),(R (R Z5628 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2987 124),(R Z6568 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R (R Z6865 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z980,Z4427,(R (R Z7824 u44 44) u108 108),Z980⟩,⟨(R u93 Z1594 93),Z5188,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3632,Z7064,(R Z295 u72 72)⟩,⟨Z1154,(R (R Z4643 u39 39) u103 103),Z1154,Z1154⟩,⟨(R Z1840 u44 44),(R (R Z5291 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2668 124),Z6086,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z502,Z3874,(R Z7289 u128 128),Z502⟩,⟨Z1330,Z4975,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z5521,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,(R (R Z6424 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4182,(R Z7666 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3035 124),Z6612,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R (R Z6925 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z4498,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5226,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z5842,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3708,Z7129,(R Z352 u103 103)⟩,⟨Z1195,Z4703,Z1195,Z1195⟩,⟨(R u45 Z1879 45),Z5421,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,Z6138,Z2750,Z2750⟩⟩,⟨⟨Z531,Z4052,(R (R Z7378 u44 44) u108 108),Z531⟩,⟨Z1360,Z4998,Z1360,Z1360⟩,⟨(R Z2157 u44 44),Z5553,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,(R (R Z6466 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4223 u39 39) u103 103),(R (R Z7705 u44 44) u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z5116,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6660,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3533,(R (R Z6975 u44 44) u108 108),Z141⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z5992,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3759,Z7158,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1221 8),Z4914,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1956,(R (R Z5456 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2777,(R (R Z6208 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z559,Z4094,(R (R Z7546 u44 44) u108 108),Z559⟩,⟨Z1408,Z5024,Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z5588,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2928 113),Z6534,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4316,(R Z7747 u128 128),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1509 29),Z5142,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z5737,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3233,Z6727,Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3255,Z6753,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4338 u39 39) u103 103),(R (R Z7752 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5148,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z5743,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3542,Z6987,(R u84 Z177 84)⟩,⟨Z1107,Z4546,Z1107,Z1107⟩,⟨Z1760,Z5254,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R Z7169 u128 128),(R u1 Z408 1)⟩,⟨(R u84 Z1232 84),Z4922,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1963,Z5463,Z1963,Z1963⟩,⟨Z2782,Z6248,Z2782,Z2782⟩⟩,⟨⟨Z564,Z4114,(R (R Z7571 u44 44) u108 108),Z564⟩,⟨Z1414,(R (R Z5032 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2230,Z5603,Z2230,Z2230⟩,⟨Z2946,(R (R Z6542 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3289 u60 60),(R (R Z6841 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z936,Z4388,(R (R Z7800 u44 44) u108 108),Z936⟩,⟨(R u29 Z1567 29),(R (R Z5170 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5791 u39 39) u103 103),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),Z3589,(R (R Z7017 u44 44) u108 108),(R u8 Z262 8)⟩,⟨Z1135,Z4619,Z1135,Z1135⟩,⟨Z1818,Z5278,Z1818,Z1818⟩,⟨Z2626,Z6066,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3830,(R (R Z7265 u44 44) u108 108),Z486⟩,⟨(R u93 Z1293 93),Z4961,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z5489,Z2044,Z2044⟩,⟨(R Z2834 u103 103),Z6382,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z612 u80 80),Z4155,(R (R Z7636 u44 44) u108 108),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z5064,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z5643,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3018,(R (R Z6576 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z6873 u128 128),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),(R (R Z4439 u39 39) u103 103),(R (R (R Z7831 u44 44) u108 108) u128 128),(R u84 Z1019 84)⟩,⟨(R u16 Z1623 16),(R (R Z5214 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3644,Z7107,Z300⟩,⟨Z1170,Z4655,Z1170,Z1170⟩,⟨Z1851,Z5297,Z1851,Z1851⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6098 u128 128),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z508,Z3879,(R (R Z7325 u44 44) u108 108),Z508⟩,⟨Z1347,Z4981,Z1347,Z1347⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨Z2853,Z6436,Z2853,Z2853⟩⟩,⟨⟨(R Z719 u80 80),Z4198,(R (R Z7671 u44 44) u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5101,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z5674,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3093 124),(R (R Z6632 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z6954,(R u1 Z104 1)⟩,⟨(R u84 Z1036 84),Z4514,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5231,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z5862,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3718,(R (R Z7145 u44 44) u108 108),(R u8 Z359 8)⟩,⟨Z1200,Z4730,Z1200,Z1200⟩,⟨Z1936,Z5430,Z1936,Z1936⟩,⟨Z2763,Z6154,Z2763,Z2763⟩⟩,⟨⟨Z542,Z4066,Z7388,Z542⟩,⟨Z1375,Z5005,Z1375,Z1375⟩,⟨Z2171,(R (R Z5562 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2878,Z6477,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4235,(R (R Z7713 u44 44) u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1498 93),Z5123,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z5721,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3180,Z6680,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3261 u128 128),Z6770,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4352,(R (R Z7769 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5155,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z5752,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3563,Z6996,(R u84 Z187 84)⟩,⟨Z1116,Z4551,Z1116,Z1116⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6024,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,Z7227,(R u65 Z446 65)⟩,⟨(R u84 Z1240 84),Z4928,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1967,Z5468,Z1967,Z1967⟩,⟨Z2786,(R (R Z6268 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z568,Z4122,(R Z7596 u128 128),Z568⟩,⟨(R (R Z1435 u20 20) u60 60),Z5040,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2235,Z5611,Z2235,Z2235⟩,⟨(R u124 Z2973 124),Z6550,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R Z6855 u128 128),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z4402,(R Z7811 u128 128),(R Z960 u20 20)⟩,⟨(R u93 Z1581 93),Z5174,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5796,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z281,Z3596,Z7028,Z281⟩,⟨Z1142,(R (R Z4630 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1824,Z5283,Z1824,Z1824⟩,⟨(R Z2651 u20 20),(R (R Z6074 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z492,Z3854,(R (R Z7273 u44 44) u108 108),Z492⟩,⟨Z1310,Z4966,Z1310,Z1310⟩,⟨(R u8 Z2048 8),Z5501,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2838 u103 103),Z6404,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4163,(R Z7642 u128 128),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1453 84),Z5069,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),Z5649,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3028 124),Z6586,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R (R Z6894 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z4462,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1628,Z5218,Z1628,Z1628⟩,⟨(R u113 Z2518 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3656,Z7113,Z340⟩,⟨Z1180,Z4670,Z1180,Z1180⟩,⟨Z1860,Z5303,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3883,(R (R Z7355 u44 44) u108 108),Z512⟩,⟨Z1353,Z4987,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z5538,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2858,Z6449,Z2858,Z2858⟩⟩,⟨⟨Z724,Z4211,Z7679,Z724⟩,⟨(R u93 Z1485 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R Z5685 u39 39) u103 103),Z2329,Z2329⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6641 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z6963,(R u65 Z118 65)⟩,⟨(R u84 Z1040 84),(R (R Z4522 u39 39) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1712,Z5238,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z5954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3733,Z7149,(R u8 Z363 8)⟩,⟨Z1205,Z4907,Z1205,Z1205⟩,⟨Z1945,Z5439,Z1945,Z1945⟩,⟨Z2770,(R Z6168 u128 128),Z2770,Z2770⟩⟩,⟨⟨Z546,Z4078,(R (R Z7505 u44 44) u108 108),Z546⟩,⟨Z1389,Z5011,Z1389,Z1389⟩,⟨(R Z2183 u108 108),Z5571,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2888 u128 128),(R Z6489 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4240,(R Z7722 u128 128),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R Z6697 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3268,Z6809,(R u65 Z23 65)⟩,⟨(R Z907 u20 20),Z4363,(R (R Z7778 u44 44) u108 108),(R Z907 u20 20)⟩,⟨Z1553,Z5160,Z1553,Z1553⟩,⟨(R u16 Z2451 16),(R (R Z5764 u39 39) u103 103),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3570,(R Z7008 u128 128),(R u65 Z221 65)⟩,⟨Z1121,Z4584,Z1121,Z1121⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6034,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3813,Z7235,Z459⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨Z1971,Z5475,Z1971,Z1971⟩,⟨(R Z2810 u39 39),Z6288,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z576 16),Z4131,(R Z7611 u128 128),(R u16 Z576 16)⟩,⟨Z1440,Z5052,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z5621,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2984 124),Z6560,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R Z6862 u128 128),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),Z4414,(R (R Z7821 u44 44) u108 108),(R u84 Z971 84)⟩,⟨(R u93 Z1591 93),Z5182,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z5803,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3617,(R (R Z7046 u44 44) u108 108),Z292⟩,⟨Z1146,(R (R Z4635 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1831,(R (R Z5287 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u124 Z2659 124),Z6081,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z499,Z3866,Z7278,Z499⟩,⟨Z1323,(R (R Z4971 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2068,(R (R Z5513 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2842,Z6416,Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4174,(R (R Z7653 u44 44) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5091,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),Z5658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3032 124),(R (R Z6601 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R (R Z6910 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z1028 84),Z4478,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5223,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2522,(R (R Z5833 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,(R (R Z7121 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1190,Z4694,Z1190,Z1190⟩,⟨(R Z1868 u108 108),Z5309,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z6130,Z2734,Z2734⟩⟩,⟨⟨Z522,Z3890,Z7371,Z522⟩,⟨Z1357,(R (R Z4994 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2133,Z5545,Z2133,Z2133⟩,⟨Z2864,Z6458,Z2864,Z2864⟩⟩,⟨⟨(R Z771 u80 80),Z4219,(R Z7696 u128 128),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5113,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5698,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,Z6971,(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z5243,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z5982,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3739,(R (R Z7153 u44 44) u108 108),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1215 8),Z4911,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1950,Z5449,Z1950,Z1950⟩,⟨Z2774,Z6188,Z2774,Z2774⟩⟩,⟨⟨Z555,(R (R Z4090 u39 39) u103 103),(R (R Z7524 u44 44) u108 108),Z555⟩,⟨Z1402,(R (R Z5021 u39 39) u103 103),Z1402,Z1402⟩,⟨(R Z2188 u108 108),Z5579,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4251,(R Z7740 u128 128),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1506 29),Z5139,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,Z6723,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3278,(R (R Z6822 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),Z4370,(R Z7793 u128 128),(R u84 Z923 84)⟩,⟨(R u29 Z1557 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5779,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,Z7013,(R u65 Z233 65)⟩,⟨Z1131,Z4603,Z1131,Z1131⟩,⟨(R Z1813 u103 103),(R (R Z5269 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3825,(R (R Z7250 u44 44) u108 108),Z478⟩,⟨(R u93 Z1281 93),Z4954,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z5483 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2820,Z6362,Z2820,Z2820⟩⟩,⟨⟨Z593,Z4142,(R (R Z7615 u44 44) u108 108),Z593⟩,⟨Z1445,Z5059,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2988 124),Z6570,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R (R Z6866 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z988,Z4428,(R (R Z7825 u44 44) u108 108),Z988⟩,⟨(R u93 Z1595 93),Z5208,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z5810,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3633,(R (R Z7088 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1155,(R (R Z4644 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1845,Z5292,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6090,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z503,Z3875,Z7312,Z503⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨(R (R Z2079 u72 72) u103 103),Z5522,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2847,Z6428,Z2847,Z2847⟩⟩,⟨⟨Z671,Z4183,(R (R Z7667 u44 44) u108 108),Z671⟩,⟨(R u29 Z1470 29),Z5096,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5665,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6614,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z6927,(R u1 Z100 1)⟩,⟨(R u84 Z1032 84),Z4500,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5227 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z5853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3710,(R (R Z7130 u44 44) u108 108),(R u8 Z354 8)⟩,⟨Z1196,Z4704,Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R (R Z5423 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R Z6142 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z533,Z4054,(R (R Z7379 u44 44) u108 108),Z533⟩,⟨Z1362,Z5000,Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z5554,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2869,(R (R Z6468 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z776,(R (R Z4224 u39 39) u103 103),Z7706,Z776⟩,⟨(R u93 Z1493 93),Z5118,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5712,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6664,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3536,Z6977,(R u8 Z159 8)⟩,⟨Z1091,Z4536,Z1091,Z1091⟩,⟨Z1750,Z5249,Z1750,Z1750⟩,⟨Z2575,Z5996,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3760,Z7159,(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1223 u20 20),Z4916,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨Z2778,Z6212,Z2778,Z2778⟩⟩,⟨⟨Z560,Z4095,(R (R Z7547 u44 44) u108 108),Z560⟩,⟨Z1409,Z5025,Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z5593,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),Z6537,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4318,(R (R Z7748 u44 44) u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1510 29),Z5143,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z5738,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3234,(R (R Z6741 u44 44) u108 108),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),(R (R Z6757 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4340 u39 39) u103 103),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z5745,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3545,(R Z6991 u128 128),(R u84 Z181 84)⟩,⟨Z1108,Z4547,Z1108,Z1108⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6010,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,Z7177,(R u65 Z434 65)⟩,⟨(R u84 Z1234 84),Z4923,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1964,Z5464,Z1964,Z1964⟩,⟨Z2783,Z6256,Z2783,Z2783⟩⟩,⟨⟨Z565,Z4115,(R Z7577 u128 128),Z565⟩,⟨Z1416,(R (R Z5034 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2231,Z5604,Z2231,Z2231⟩,⟨Z2965,(R (R Z6544 u44 44) u108 108),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z6843,(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R (R Z4390 u39 39) u103 103),(R (R Z7801 u44 44) u108 108),(R Z957 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5171 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z5792 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3591,(R (R Z7018 u44 44) u108 108),(R u8 Z263 8)⟩,⟨Z1136,(R (R Z4622 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1819,Z5279,Z1819,Z1819⟩,⟨Z2628,Z6068,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3843,Z7267,Z488⟩,⟨Z1304,Z4962,Z1304,Z1304⟩,⟨(R u8 Z2045 8),Z5494,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2835,Z6386,Z2835,Z2835⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4156,Z7637,(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),(R (R Z5065 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2305 45),Z5645,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3021 u60 60),Z6580,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R Z6882 u128 128),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z4451,(R (R (R Z7832 u44 44) u108 108) u128 128),(R u84 Z1021 84)⟩,⟨Z1624,Z5215,Z1624,Z1624⟩,⟨(R u113 Z2515 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3649,Z7110,(R u8 Z306 8)⟩,⟨Z1172,Z4658,Z1172,Z1172⟩,⟨Z1854,Z5299,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6102,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z3880,(R (R Z7336 u44 44) u108 108),Z509⟩,⟨Z1348,Z4982,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R (R Z5534 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2854,Z6440,Z2854,Z2854⟩⟩,⟨⟨(R Z720 u80 80),Z4203,(R (R (R Z7672 u44 44) u108 108) u128 128),(R Z720 u80 80)⟩,⟨(R u29 Z1478 29),Z5102,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),Z5675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6634 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z6958 u128 128),(R u65 Z115 65)⟩,⟨(R u84 Z1037 84),Z4516,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z5864,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3719,Z7146,(R u8 Z360 8)⟩,⟨Z1201,Z4731,Z1201,Z1201⟩,⟨Z1937,Z5432,Z1937,Z1937⟩,⟨Z2764,Z6156,Z2764,Z2764⟩⟩,⟨⟨Z543,Z4070,(R Z7391 u128 128),Z543⟩,⟨Z1376,Z5007,Z1376,Z1376⟩,⟨Z2179,(R (R Z5564 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2882,Z6478,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z783 16),Z4236,(R (R Z7714 u44 44) u108 108),(R u16 Z783 16)⟩,⟨(R u93 Z1499 93),Z5125,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z5723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3181,(R Z6688 u128 128),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,(R (R Z6772 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z883,Z4354,Z7771,Z883⟩,⟨(R u93 Z1535 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3564,Z7001,(R Z189 u72 72)⟩,⟨Z1117,(R (R Z4560 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1773,(R (R Z5260 u39 39) u103 103),Z1773,Z1773⟩,⟨(R u49 Z2591 49),(R Z6026 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,Z7230,(R u65 Z447 65)⟩,⟨Z1242,(R (R Z4929 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1968,Z5469,Z1968,Z1968⟩,⟨Z2787,Z6272,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z570 16),Z4123,Z7597,(R u16 Z570 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5041,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z5613,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2975 124),Z6552,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R (R Z6856 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),Z4404,(R Z7814 u128 128),(R u84 Z967 84)⟩,⟨(R u93 Z1582 93),Z5176,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z5797,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3613,(R Z7030 u128 128),Z282⟩,⟨Z1143,(R (R Z4631 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1825,Z5284,Z1825,Z1825⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6076 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z496,Z3855,(R (R Z7274 u44 44) u108 108),Z496⟩,⟨Z1311,Z4967,Z1311,Z1311⟩,⟨(R u8 Z2049 8),Z5502,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2839 u103 103),Z6408,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4167,(R (R Z7645 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5071,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3029 124),Z6588,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,Z6896,(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4463,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1643,Z5220,Z1643,Z1643⟩,⟨(R u113 Z2519 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3671,Z7114,Z343⟩,⟨Z1181,Z4671,Z1181,Z1181⟩,⟨Z1863,Z5305,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z6122,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z516,Z3884,Z7362,Z516⟩,⟨Z1354,Z4990,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z6451,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z729 16),Z4212,(R Z7681 u128 128),(R u16 Z729 16)⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z6644 u44 44) u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R (R Z6964 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z1041 84),(R (R Z4523 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1723,(R (R Z5239 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z5958,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3735,Z7150,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1209 8),Z4908,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1946,Z5441,Z1946,Z1946⟩,⟨Z2771,Z6184,Z2771,Z2771⟩⟩,⟨⟨Z547,Z4079,Z7507,Z547⟩,⟨Z1390,(R (R Z5013 u39 39) u103 103),Z1390,Z1390⟩,⟨(R Z2184 u108 108),Z5572,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2890 u128 128),Z6500,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4246,(R Z7726 u128 128),(R u16 Z787 16)⟩,⟨(R u29 Z1503 29),Z5133,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3206 u128 128),(R Z6700 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3272,(R (R Z6811 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),Z4364,(R (R Z7779 u44 44) u108 108),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),Z5161,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2455 16),(R (R Z5766 u39 39) u103 103),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R (R Z7009 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1122,Z4588,Z1122,Z1122⟩,⟨Z1799,Z5264,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6036,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z3820,(R Z7237 u128 128),Z471⟩,⟨(R u29 Z1255 29),Z4933,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5476,Z1972,Z1972⟩,⟨Z2815,(R Z6292 u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z577 16),Z4132,(R (R Z7612 u44 44) u108 108),(R u16 Z577 16)⟩,⟨Z1442,Z5053,Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z5623,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2985 124),Z6564,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R (R Z6863 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z972 84),Z4416,(R (R (R Z7822 u44 44) u108 108) u128 128),(R u84 Z972 84)⟩,⟨(R u93 Z1592 93),Z5183,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5806,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3619,Z7056,Z293⟩,⟨Z1147,(R (R Z4636 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1834,(R (R Z5288 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6082,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z500,Z3868,(R Z7282 u128 128),Z500⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨Z2070,Z5516,Z2070,Z2070⟩,⟨Z2844,Z6418,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4175,(R (R Z7660 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1458 124),Z5092,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z5661,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3033 124),(R (R Z6602 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R Z6916 u128 128),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),Z4479,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5224,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3677,Z7123,(R (R Z350 u72 72) u103 103)⟩,⟨Z1191,Z4696,Z1191,Z1191⟩,⟨(R Z1869 u108 108),Z5312,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2748,Z6134,Z2748,Z2748⟩⟩,⟨⟨Z525,Z4050,(R Z7376 u128 128),Z525⟩,⟨Z1358,Z4995,Z1358,Z1358⟩,⟨Z2136,Z5547,Z2136,Z2136⟩,⟨Z2865,Z6460,Z2865,Z2865⟩⟩,⟨⟨(R Z772 u80 80),Z4220,(R (R Z7698 u44 44) u108 108),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6654,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3530,Z6972,(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z4531,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z5245,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z5984,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3756,(R (R Z7154 u44 44) u108 108),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1216,Z4912,Z1216,Z1216⟩,⟨Z1951,Z5454,Z1951,Z1951⟩,⟨Z2775,Z6194,Z2775,Z2775⟩⟩,⟨⟨Z556,(R (R Z4091 u39 39) u103 103),(R (R Z7532 u44 44) u108 108),Z556⟩,⟨Z1406,Z5022,Z1406,Z1406⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4252,(R (R Z7741 u44 44) u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1507 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z5733,Z2382,Z2382⟩,⟨Z3211,(R (R Z6724 u44 44) u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3279,(R Z6828 u128 128),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),Z4374,(R (R Z7797 u44 44) u108 108),(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R (R Z5166 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5784,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z244,Z3581,Z7014,Z244⟩,⟨Z1132,Z4604,Z1132,Z1132⟩,⟨(R Z1814 u103 103),Z5275,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6054,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,Z3826,(R Z7256 u128 128),Z480⟩,⟨(R u93 Z1286 93),Z4955,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z5484 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2822,(R (R Z6374 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z594,Z4146,(R (R (R Z7617 u44 44) u108 108) u128 128),Z594⟩,⟨(R u124 Z1446 124),Z5060,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2300 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,Z6572,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R (R Z6867 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),Z4434,(R (R (R Z7826 u44 44) u108 108) u128 128),(R u84 Z1016 84)⟩,⟨Z1604,Z5210,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z5816,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3639,Z7099,(R Z297 u72 72)⟩,⟨Z1158,(R (R Z4647 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1847,Z5293,Z1847,Z1847⟩,⟨(R u124 Z2671 124),Z6092,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z504,Z3876,(R (R Z7313 u44 44) u108 108),Z504⟩,⟨Z1341,Z4978,Z1341,Z1341⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5524 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2849,Z6430,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z682 16),Z4187,(R (R Z7668 u44 44) u108 108),(R u16 Z682 16)⟩,⟨(R u29 Z1471 29),Z5097,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z5668,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),Z6616,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z6950,(R u1 Z101 1)⟩,⟨(R u84 Z1033 84),Z4506,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z5855,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3712,Z7132,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1197,Z4714,Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z5425,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,(R (R Z6144 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨Z536,Z4055,(R (R Z7380 u44 44) u108 108),Z536⟩,⟨Z1368,Z5002,Z1368,Z1368⟩,⟨(R Z2159 u44 44),(R (R Z5559 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2870,Z6470,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z778 16),Z4227,Z7707,(R u16 Z778 16)⟩,⟨(R u93 Z1495 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z6668,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3538,(R Z6981 u128 128),(R Z165 u20 20)⟩,⟨Z1095,Z4538,Z1095,Z1095⟩,⟨Z1755,(R (R Z5250 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z5998,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3761,(R Z7162 u128 128),(R u8 Z372 8)⟩,⟨(R u84 Z1228 84),Z4917,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1960,Z5459,Z1960,Z1960⟩,⟨Z2779,Z6228,Z2779,Z2779⟩⟩,⟨⟨Z561,Z4102,(R (R Z7548 u44 44) u108 108),Z561⟩,⟨Z1410,(R (R Z5029 u39 39) u103 103),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z5599,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),Z6538,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4326,(R (R Z7749 u44 44) u108 108),(R u16 Z796 16)⟩,⟨(R u93 Z1527 93),Z5144,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z5739,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3235,Z6743,Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3259 u128 128),Z6766,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4350,Z7754,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5151,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z5746,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z182,Z3546,Z6993,Z182⟩,⟨Z1111,Z4548,Z1111,Z1111⟩,⟨Z1762,Z5257,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6012,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R (R Z7181 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1236,Z4924,Z1236,Z1236⟩,⟨Z1965,(R (R Z5465 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2784,Z6260,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z566 16),Z4118,(R (R Z7581 u44 44) u108 108),(R u16 Z566 16)⟩,⟨Z1419,(R (R Z5035 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2232,Z5606,Z2232,Z2232⟩,⟨(R Z2968 u60 60),Z6546,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R Z6847 u128 128),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R (R Z4391 u39 39) u103 103),(R (R (R Z7802 u44 44) u108 108) u128 128),(R Z958 u20 20)⟩,⟨(R u29 Z1569 29),Z5172,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3594,(R (R (R Z7021 u44 44) u108 108) u128 128),Z267⟩,⟨Z1137,(R (R Z4623 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1821,Z5280,Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z6070,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z489,Z3847,(R Z7271 u128 128),Z489⟩,⟨Z1307,Z4964,Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z5495,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2836 u103 103),(R Z6400 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4158 u39 39) u103 103),Z7638,(R (R Z614 u80 80) u108 108)⟩,⟨Z1451,Z5067,Z1451,Z1451⟩,⟨(R u45 Z2306 45),Z5646,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3023 u60 60),Z6582,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,Z6887,(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z4454,Z7833,(R u84 Z1022 84)⟩,⟨(R u16 Z1625 16),Z5216,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2516 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3651,(R (R Z7111 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1177,Z4659,Z1177,Z1177⟩,⟨Z1856,Z5301,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6114,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z3881,(R Z7342 u128 128),Z510⟩,⟨Z1349,(R (R Z4983 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2855,Z6444,Z2855,Z2855⟩⟩,⟨⟨(R Z721 u80 80),Z4207,(R Z7677 u128 128),(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),Z5104,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6636 u44 44) u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z6960,(R u65 Z116 65)⟩,⟨(R u84 Z1038 84),Z4518,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z5865,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3722,Z7147,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1203,Z4904,Z1203,Z1203⟩,⟨Z1940,Z5434,Z1940,Z1940⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨Z544,Z4071,(R (R Z7494 u44 44) u108 108),Z544⟩,⟨Z1380,Z5008,Z1380,Z1380⟩,⟨Z2180,(R (R Z5565 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2885,Z6484,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z784 16),Z4238,(R (R (R Z7717 u44 44) u108 108) u128 128),(R u16 Z784 16)⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z5724,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3182,Z6692,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3266,(R (R Z6799 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),Z4356,(R (R Z7776 u44 44) u108 108),(R Z905 u20 20)⟩,⟨(R u93 Z1536 93),Z5158,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2433 u103 103),Z5757,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z194,Z3566,(R (R Z7002 u44 44) u108 108),Z194⟩,⟨Z1118,Z4568,Z1118,Z1118⟩,⟨Z1774,Z5261,Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R Z6028 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,(R (R Z7231 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u84 Z1245 84),Z4930,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1969,Z5472,Z1969,Z1969⟩,⟨Z2796,Z6276,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z571 16),Z4124,(R (R Z7598 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5047,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z5618,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2976 124),Z6554,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z6858,(R u1 Z38 1)⟩,⟨(R u84 Z968 84),Z4406,(R (R Z7818 u44 44) u108 108),(R u84 Z968 84)⟩,⟨(R u93 Z1583 93),Z5178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z5800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z290,Z3614,(R Z7033 u128 128),Z290⟩,⟨Z1144,(R (R Z4632 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1828,(R (R Z5285 u39 39) u103 103),Z1828,Z1828⟩,⟨(R (R Z2653 u20 20) u60 60),Z6078,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z497,Z3857,(R (R Z7275 u44 44) u108 108),Z497⟩,⟨Z1321,Z4968,Z1321,Z1321⟩,⟨(R u8 Z2050 8),Z5504,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,Z6410,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4170,Z7647,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5072,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z5654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3030 124),Z6596,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z6897,(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),Z4466,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1653 u80 80),Z5221,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2520 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,(R Z7117 u128 128),(R Z347 u72 72)⟩,⟨Z1182,Z4675,Z1182,Z1182⟩,⟨(R Z1865 u108 108),Z5306,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),Z6126,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,Z3885,(R (R Z7363 u44 44) u108 108),Z518⟩,⟨Z1355,Z4991,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2860,Z6454,Z2860,Z2860⟩⟩,⟨⟨Z750,Z4215,(R Z7684 u128 128),Z750⟩,⟨(R u93 Z1487 93),Z5110,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5688,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z6648 u44 44) u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z6966,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z4524 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,Z5241,Z1729,Z1729⟩,⟨(R u113 Z2553 113),Z5968,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3737,(R Z7151 u128 128),(R u8 Z365 8)⟩,⟨Z1210,Z4909,Z1210,Z1210⟩,⟨Z1947,Z5443,Z1947,Z1947⟩,⟨Z2772,Z6185,Z2772,Z2772⟩⟩,⟨⟨Z550,Z4086,Z7509,Z550⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z5573,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2891 u128 128),Z6504,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4247,(R Z7729 u128 128),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1504 29),Z5136,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3207 u128 128),Z6704,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3273,(R Z6817 u128 128),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),Z4366,(R (R Z7780 u44 44) u108 108),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z5163,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u44 44),(R (R Z5767 u39 39) u103 103),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3577,Z7011,(R u65 Z227 65)⟩,⟨Z1124,(R (R Z4591 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1811,Z5266,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z3821,(R (R Z7241 u44 44) u108 108),Z472⟩,⟨(R u29 Z1260 29),Z4935,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2817,Z6354,Z2817,Z2817⟩⟩,⟨⟨Z579,Z4136,(R (R Z7613 u44 44) u108 108),Z579⟩,⟨(R u124 Z1443 124),Z5056,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,(R (R Z5627 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z2986 124),(R Z6566 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R (R Z6864 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z979,Z4418,(R (R Z7823 u44 44) u108 108),Z979⟩,⟨(R u93 Z1593 93),Z5185,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5807,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3620,(R (R Z7061 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1148,(R (R Z4642 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1837,(R (R Z5290 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u124 Z2665 124),Z6084,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z501,Z3873,(R Z7286 u128 128),Z501⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨Z2073,Z5520,Z2073,Z2073⟩,⟨Z2845,Z6420,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4176,Z7662,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5093,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),Z5662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3034 124),(R (R Z6604 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z6924,(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),(R (R Z4483 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5225,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3707,(R Z7127 u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨Z1193,Z4702,Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z5420,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2749,Z6136,Z2749,Z2749⟩⟩,⟨⟨Z530,Z4051,(R (R Z7377 u44 44) u108 108),Z530⟩,⟨Z1359,Z4997,Z1359,Z1359⟩,⟨Z2156,(R (R Z5551 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2866,Z6462,Z2866,Z2866⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4222 u39 39) u103 103),(R Z7704 u128 128),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5115,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z5701,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6656,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,Z6974,(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z4533,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z5246,Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z5990,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3758,(R (R (R Z7157 u44 44) u108 108) u128 128),(R u8 Z369 8)⟩,⟨(R u8 Z1217 8),(R (R Z4913 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1954,Z5455,Z1954,Z1954⟩,⟨Z2776,(R (R Z6206 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z557,(R (R Z4092 u39 39) u103 103),(R (R Z7539 u44 44) u108 108),Z557⟩,⟨Z1407,Z5023,Z1407,Z1407⟩,⟨Z2209,Z5582,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6528,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z793 16),Z4314,Z7743,(R u16 Z793 16)⟩,⟨(R u29 Z1508 29),Z5141,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z5734,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,Z6726,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3280,Z6831,(R u65 Z29 65)⟩,⟨Z926,Z4378,(R (R Z7798 u44 44) u108 108),Z926⟩,⟨(R u29 Z1565 29),(R (R Z5167 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5785,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3582,(R Z7015 u128 128),Z247⟩,⟨Z1133,Z4608,Z1133,Z1133⟩,⟨Z1815,Z5276,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6058,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z482,Z3827,(R (R Z7258 u44 44) u108 108),Z482⟩,⟨(R u93 Z1287 93),Z4956,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R (R Z5486 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2828,(R (R Z6376 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z599,Z4147,Z7618,Z599⟩,⟨(R u84 Z1447 84),Z5061,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2301 45),Z5638,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z6573 u44 44) u108 108),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R (R (R Z6868 u44 44) u108 108) u128 128),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),Z4435,(R (R Z7828 u44 44) u108 108),(R u84 Z1017 84)⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3641,(R (R Z7100 u44 44) u108 108),Z298⟩,⟨Z1167,(R (R Z4648 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1848,Z5294,Z1848,Z1848⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6094,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z506,Z3877,Z7323,Z506⟩,⟨Z1343,Z4979,Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),Z5525,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2851,Z6432,Z2851,Z2851⟩⟩,⟨⟨Z696,Z4188,(R (R Z7669 u44 44) u108 108),Z696⟩,⟨(R u29 Z1473 29),Z5098,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z5670,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3082 124),Z6624,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,Z6951,(R u1 Z102 1)⟩,⟨(R u84 Z1034 84),Z4510,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5229,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z5858,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3715,(R Z7136 u128 128),(R u8 Z356 8)⟩,⟨Z1198,Z4716,Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5426,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6150,Z2757,Z2757⟩⟩,⟨⟨Z539,Z4056,(R (R (R Z7382 u44 44) u108 108) u128 128),Z539⟩,⟨Z1369,Z5003,Z1369,Z1369⟩,⟨Z2161,(R (R Z5560 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2872,Z6472,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4231,(R Z7711 u128 128),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1496 93),Z5121,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5718,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3169,Z6674,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3539,Z6983,(R u84 Z175 84)⟩,⟨Z1101,Z4539,Z1101,Z1101⟩,⟨Z1756,Z5251,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R (R Z6002 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3762,Z7163,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1229,Z4919,Z1229,Z1229⟩,⟨Z1961,Z5460,Z1961,Z1961⟩,⟨Z2780,Z6238,Z2780,Z2780⟩⟩,⟨⟨Z562,Z4103,(R (R Z7549 u44 44) u108 108),Z562⟩,⟨Z1411,(R (R Z5030 u39 39) u103 103),Z1411,Z1411⟩,⟨(R Z2213 u44 44),(R (R Z5600 u39 39) u103 103),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2939 113),Z6539,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4334,(R (R Z7750 u44 44) u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1528 93),Z5146,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z5741,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,Z6744,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32002 ok32002)
