import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s36747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 98967590576260) (lf 95668115193886) (lf 98967590576260) (lf 98967590576260)) (node (lf 12685058205) (lf 9372081008709192351820) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 6493992579054663139336) (lf 6510338129) (lf 6510338129))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577771) (lf 100067101294636) (lf 130304007577771) (lf 130304007577771)) (node (lf 127007083520135) (lf 1044920335097200652) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241481) (lf 127552879132686) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 9371810759746200797200) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 116559910174766) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 15570526312) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549861) (lf 129754184122416) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 1245208) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 1071957876786708536) (lf 6510272537) (lf 6510272537)) (node (lf 2089153) (lf 8560118003799113007142) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 9371765731446508404766) (lf 3288653861) (lf 3288653861)) (node (lf 8523341855) (lf 9298122900026426048596) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 9076545756577952743432) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 5829873768000938803216) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 7896125292435443646508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416069) (lf 1130504671069667342) (lf 5436416069) (lf 5436416069)) (node (lf 13429720636300764741676) (lf 135249997512726) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 9298167898639304491024) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308920467) (lf 7084369478396991160372) (lf 16308920467) (lf 16308920467)) (node (lf 114912724066449) (lf 1130511269615927332) (lf 114912724066449) (lf 114912724066449)) (node (lf 13798700558169410289718) (lf 135253084520516) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900690) (lf 9297870667660967264284) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 109964048269376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 7674728336952530599984) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 3825606665) (lf 139648580960286) (lf 3825606665) (lf 3825606665)) (node (lf 1441187619047669808) (lf 1130493675550572552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 7084324422609508073488) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 792718756635082774) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438291503) (lf 7305739397988488773654) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 6641602569237720039448) (lf 14161207443) (lf 14161207443)) (node (lf 12685090997) (lf 109963242962996) (lf 12685090997) (lf 12685090997)) (node (lf 1089988771796639890) (lf 891803996086911014) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023657) (lf 135256305746036) (lf 2023657) (lf 2023657))) (node (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 9371900858127027437632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1108016360619688046) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 8560181070686570725444) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 95669054717996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117111478853765) (lf 1071941932593037320) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 98965710602256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 7527136368864564609070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 11006861348) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 134151425392676) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670917) (lf 7379517368183718068248) (lf 14295670917) (lf 14295670917)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1130517867491098672) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 7305793448880598712356) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 139648446742556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 117661166649416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 6715425577628246376478) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091037) (lf 138552693194836) (lf 16980091037) (lf 16980091037)) (node (lf 15101305041) (lf 8560027915313891016712) (lf 15101305041) (lf 15101305041))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 7896071249239915102252) (lf 103915728511141) (lf 103915728511141)) (node (lf 126457260597382) (lf 1130537656284774412) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040960235) (lf 8560027918612425900046) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 9298059812248247402512) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 138550143057966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 15973179502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 108863999754296) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 9371900836136794882072) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 7896161326730020814902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704851481) (lf 1107986673805738040) (lf 5704851481) (lf 5704851481)) (node (lf 139654889996480) (lf 8560181054193896308774) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 3825606695) (lf 9298023791147809767454) (lf 3825606695) (lf 3825606695)) (node (lf 12819292335) (lf 9372081013107238862932) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 7674638242969750470664) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000833945388945089052676) (lf 85771570872336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 116559775957036) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899512329) (lf 1130531059349127182) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590605) (lf 8560027923010472411158) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559497) (lf 6346382606463792283672) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 8264961099116549947444) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 1130531060825522212) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 130855172161606) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 9076689893756261417008) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786848202788) (lf 117658348077086) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12953526449) (lf 1130500272620437512) (lf 12953526449) (lf 12953526449)) (node (lf 16443547813) (lf 8560181037701221892104) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 9297933711458680799248) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747652) (lf 1130511268676403222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663206) (lf 7674737329858134196246) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12147990675) (lf 7379481339386699038744) (lf 12147990675) (lf 12147990675)) (node (lf 12685058213) (lf 112162266251316) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262509879364) (lf 1130531060959739942) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007225) (lf 7305658340891777351716) (lf 2007225) (lf 2007225))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 9372081002112122585152) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 6789032397843495747592) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899086345) (lf 3277175) (lf 4899086345) (lf 4899086345)) (node (lf 59926403964965) (lf 7527082324569524437036) (lf 59926403964965) (lf 59926403964965)) (node (lf 954875284611965060) (lf 1107970729612066824) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257863) (lf 135249326424076) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 7379517363785671557136) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 11812429872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329415221) (lf 107763280150566) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087250788484) (lf 105563317338136) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015777091735) (lf 9298023804341949300790) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1071953478740197424) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980484317) (lf 8707908128071660404772) (lf 16980484317) (lf 16980484317))) (node (node (lf 855771350710796430) (lf 9371900838335818137628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 9372081006510169096264) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8707538817509052563464) (lf 8523620447) (lf 8523620447)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 7822230222052832739358) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 138552827412566) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 6641512492847125954576) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 7527172396562072010796) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 10403037198) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 96767089967126) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 116557896908816) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 9298113871936450363438) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 16846340214) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664330421) (lf 130854232637496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549285556453179416) (lf 1130531062973005892) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3285391) (lf 9076843010646034153510) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 112160789856286) (lf 7046897703) (lf 7046897703)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 7379409277394614468624) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 139649520484396) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 1107970730014720014) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 6789149499130388987926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936845489248256140) (lf 85772107743256) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11363716799950966136882) (lf 7527136372163099492404) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1008921229187940496) (lf 1130537657895387172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 129756331606096) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410057) (lf 95667980976156) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 117660629778496) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1071984265065775208) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 8707908134668730171440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 7181017131) (lf 9371954882630858309662) (lf 7181017131) (lf 7181017131)) (node (lf 11953940565911115726917) (lf 1130511267736879112) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7449944167) (lf 9003056017858387312648) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 7084333429808762830864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 7084369475098456277038) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044949476249731208) (lf 1130533258909286422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017630382) (lf 96768029491236) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12147990681) (lf 7895990173451506008088) (lf 12147990681) (lf 12147990681)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1130537658029604902) (lf 16443416773) (lf 16443416773)) (node (lf 1024123) (lf 6789194542823244169252) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606860) (lf 7822338307344378200092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 117661166649416) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 6124958618387998687240) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 9003056051943247773766) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 98967589650476) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 738675560435449868) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7674674273965792755724) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 9297978747454954586128) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 109962840309806) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 16845832248) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781798484) (lf 129753513033766) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1130538758212337712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884496544902398014) (lf 7231916401692590342182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 139651667968076) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 101164197019656) (lf 8523603999) (lf 8523603999)) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 126456052433063) (lf 7084369466302363254814) (lf 126456052433063) (lf 126456052433063)) (node (lf 4228309023) (lf 2064508) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 7822104113566684741648) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 1130494775464869902) (lf 5436416071) (lf 5436416071)) (node (lf 68726792478797) (lf 114359276273686) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 9371909855430677545006) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010118275088) (lf 1130500274499485732) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975260727) (lf 114362363281476) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 7526983236581629083676) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 9372080996614564446262) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 1130538759554515012) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 8560118009296671146032) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 116558836432926) (lf 7046832165) (lf 7046832165)) (node (lf 11806208975238779568176) (lf 1130485978969063432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 8707691939896383438856) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 9297870661063897497616) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 9371900847131911159852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 738675561106538518) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 6789194535126662774806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237139) (lf 9297861658262689251352) (lf 1237139) (lf 1237139)) (node (lf 12148170917) (lf 8265006135112823734324) (lf 12148170917) (lf 12148170917)) (node (lf 14295916691) (lf 1130500274633703462) (lf 14295916691) (lf 14295916691)) (node (lf 140204310192311) (lf 129757942218856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416393353) (lf 7822230220953321111580) (lf 12416393353) (lf 12416393353)) (node (lf 499755) (lf 139650862661696) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1130538761970434152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9002902921859335503928) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 6641611587432091074604) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 1130517864806744072) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 90169349013516) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 100067235512366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 1107970730551590934) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 114360215797796) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670937) (lf 98966247473176) (lf 14295670937) (lf 14295670937)) (node (lf 65424633258007) (lf 116560312827956) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 1130504673351368752) (lf 7986667591) (lf 7986667591)) (node (lf 2056435) (lf 7305739405685070168100) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 7896161336625625464904) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 6051207670890045292552) (lf 14832804045) (lf 14832804045)) (lf 3359023))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 7527091331768779194412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736550504451858438) (lf 1130500272888872972) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266164902) (lf 91268994875406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908618) (lf 105562780467216) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362477585) (lf 112161863598126) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 13288562758) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549875) (lf 107763951239216) (lf 16980549875) (lf 16980549875))) (node (node (lf 47832447049751) (lf 9298077831044803428376) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 1130512370469748792) (lf 6510272597) (lf 6510272597)) (node (lf 9408965512754617893054) (lf 9076590809066900946982) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 94568603549726) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 9371900864724097204300) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 127552476479496) (lf 17114587351) (lf 17114587351)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 125356406571173) (lf 7895990176750040891422) (lf 125356406571173) (lf 125356406571173)) (node (lf 16980091061) (lf 117661971955796) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 6789140484234552836104) (lf 6510321745) (lf 6510321745))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 9371765739143089799212) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044231) (lf 1130531059214909452) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542600) (lf 130851414065166) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854093) (lf 109960827043856) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446912544912) (lf 117659421818926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132676) (lf 16846225512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549845) (lf 130853695766576) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421443301511) (lf 138548666662936) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 1490998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839069209) (lf 1130534360702631992) (lf 5839069209) (lf 5839069209)) (node (lf 2072801) (lf 8707691956389057855526) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 3825524773) (lf 7527136360068471586846) (lf 3825524773) (lf 3825524773)) (node (lf 12953575607) (lf 123159530176596) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 6789194527430081380360) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 7084252365015470014480) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 1130511268139532302) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 6125057705276382412822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316510998665) (lf 138548129792016) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089971177462849682) (lf 7379517383576880857140) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 891802896575283236) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798732086115580952630) (lf 114362497499206) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026202252887867526) (lf 6641602571436743295004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 9298059838636526469184) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 8560172052492199690288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 7046897713) (lf 116558836432926) (lf 7046897713) (lf 7046897713)) (node (lf 1441187618913452080) (lf 747682759421771784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 94567664025616) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 1130500273559961622) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648378493627318318) (lf 7674674279463350894614) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10537345171) (lf 7527046284777389129752) (lf 10537345171) (lf 10537345171)) (node (lf 12416622757) (lf 7822320306140008218676) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 2023609) (lf 6494001601647080685604) (lf 2023609) (lf 2023609))) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 117660629778496) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130538762373087342) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8707755023276515573828) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9371729710346070769708) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196806) (lf 98965710602256) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959233624260750) (lf 105564793733166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 16845668388) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 135250937036836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035399300) (lf 100065759117336) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1044931880975925296) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 8560172045895129923620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86441664369572064459407374) (lf 7896161312436369653788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9298122893429356281928) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 7305586267904576503816) (lf 16980353181) (lf 16980353181)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7379508364282998194206) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 139652204838996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 8707601867903835865096) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789254) (lf 1107970729880502284) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726091) (lf 8560036925811680657422) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 112159850332176) (lf 44533509398543) (lf 44533509398543)) (node (lf 105564995960976) (lf 139649654702126) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854107422429315212) (lf 16846274670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443416757) (lf 114361557975096) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (node (lf 6510157849) (lf 1130538758749208632) (lf 6510157849) (lf 6510157849)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 9371810767442782191646) (lf 3288653833) (lf 3288653833)) (node (lf 12819292319) (lf 138552827412566) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 6346391609265000529936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 1071941932995690510) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 8707601875600417259542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 792713258540826760) (lf 6715317487938654404632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 100067638165556) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 1130533259848810532) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 134153707094086) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301641) (lf 9297933718055750565916) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 9298077853035035983936) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 8560226095687728234544) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 828747552714588168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 8707754990291166740488) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 9371720687753653223440) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 936859236700815496) (lf 1130512368188047382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 8560181045397803286550) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295474323) (lf 7527055291976643887128) (lf 14295474323) (lf 14295474323)) (node (lf 16443220149) (lf 112162266251316) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 1130533259983028262) (lf 14295916741) (lf 14295916741)) (node (lf 16443580601) (lf 8560036937906308562980) (lf 16443580601) (lf 16443580601))) (node (node (lf 1279055281468424204) (lf 109961632350236) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2056381) (lf 112163608428616) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 8559919828922833928200) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 8560226107782356140102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899151881) (lf 3342711) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964941) (lf 98967589650476) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026932878649892996) (lf 1130538755527983112) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257831) (lf 8560036924712169029644) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365777) (lf 9298023799943902789678) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082885) (lf 11812167728) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727329300565) (lf 108862791794726) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087519223940) (lf 7822284261949826400280) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 135802505339063) (lf 9371810780636921724982) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1130534360165761072) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980484285) (lf 9003056033251550101540) (lf 16980484285) (lf 16980484285))) (node (node (lf 999886538786652302) (lf 117658213859356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592287) (lf 139652339056726) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 6789149491433807593480) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 7379382255796850196496) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 109962706092076) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 16845488142) (lf 4899528773) (lf 4899528773)) (node (lf 15772246187) (lf 101165136543766) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 117657408552976) (lf 44533509398537) (lf 44533509398537)) (node (lf 3557187603) (lf 9371900848231422787630) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 747687708499165220) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298262528114529304756) (lf 134152767569976) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145171) (lf 9372080980121890029592) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 9371909859828724056118) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054145536024) (lf 1130533261996294212) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293443) (lf 7231952435987167510576) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 7046750217) (lf 7822338308443889827870) (lf 7046750217) (lf 7046750217)) (node (lf 17114325151) (lf 1130480481410842632) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 7305739390291907379208) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 86871082516496) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 7896161321232462676012) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028745) (lf 1130538755930636302) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598572) (lf 8560036930209727168534) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489248256136) (lf 7822122132363240767512) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11363716799950966136868) (lf 105565196386356) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1107975678689460260) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 130855843250256) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 95667980976156) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 123158187999296) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 1130534363923857512) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 9003056039848619868208) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783114616842) (lf 138549069316126) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11953868503918762827780) (lf 891797947497889800) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986815079) (lf 9076842994153359736840) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582794) (lf 7527055287578597376016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131404458746023) (lf 100067235512366) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 1071941933532561430) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 101166076067876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295474329) (lf 95667712540696) (lf 14295474329) (lf 14295474329)) (node (lf 31339772698647) (lf 1474612) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 1107976778201088038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040507) (lf 8560081973902582349860) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606860) (lf 112160655638556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 1638472) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 6789041405042750504968) (lf 15101305037) (lf 15101305037)) (lf 3375405))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229559387750471) (lf 1130493675819008012) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577781959) (lf 8707800028486463782924) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 9371765723749927010320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362477613) (lf 7896107279136445759534) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 13154607172) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936101522781667380) (lf 130853024677926) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 9371846809433940754486) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 882806692436803640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544365527102) (lf 7305703377987562766374) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7896161338824648720460) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 107761266884616) (lf 15101321431) (lf 15101321431)) (lf 3440961)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 126455515504774) (lf 7379517371482252951582) (lf 126455515504774) (lf 126455515504774)) (node (lf 8523341879) (lf 2080894) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 7895891089861657165840) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 9298059827641410191404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 792718756098211854) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478765) (lf 127553416003606) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316511015053) (lf 139647641436176) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 138550143057966) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791027728) (lf 828752501791981604) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 69826975162455) (lf 127556503011396) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145159) (lf 86871887822876) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 1130517868967493702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 8707691961886615994416) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 3825508361) (lf 117658348077086) (lf 3825508361) (lf 3825508361)) (node (lf 11806208975238779568176) (lf 10402988040) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9002839845076273135624) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 1130493676490096662) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413527748780) (lf 7305703369191469744150) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1466515) (lf 9371648634557661675544) (lf 1466515) (lf 1466515)) (node (lf 134702322573477) (lf 105565196386356) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 828753601303609382) (lf 16309215443) (lf 16309215443)) (node (lf 9372058511608756486326) (lf 135255500439656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101165338640520) (lf 98966515908636) (lf 101165338640520) (lf 101165338640520)) (node (lf 516147) (lf 7896161332227578953792) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130534364192292972) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8560226100085774745656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 7084333445201925619756) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 1044920334828765192) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 96766418878476) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 9297942718657935556624) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959783715651750) (lf 9297978763947629002798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 1130538756467507222) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990661) (lf 98966247473176) (lf 12147990661) (lf 12147990661)) (node (lf 65424633159703) (lf 9371900851529957670964) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 1130511270421233712) (lf 5839052823) (lf 5839052823)) (node (lf 2056427) (lf 8560118002699601379364) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 117658213859356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 6124994647185017716744) (lf 16980353237) (lf 16980353237)) (lf 3457327))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238057828838834188) (lf 100067101294636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1468229559387742214) (lf 828747552983023628) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1908841) (lf 96766553096206) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908614) (lf 7822284257551779889168) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783085) (lf 7822338317239982850094) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960662733) (lf 16845946950) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662549) (lf 108863462883376) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546404981246148614) (lf 9371864807339775852568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 9298077847537477845046) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167561) (lf 1044936279022436408) (lf 5839167561) (lf 5839167561)) (node (lf 2089213) (lf 7231952430489609371686) (lf 2089213) (lf 2089213))) (node (node (lf 10773348927599370608644) (lf 94568603549726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559213) (lf 117661435084876) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 129751499767816) (lf 14967038111) (lf 14967038111)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 95668115193886) (lf 125355869642884) (lf 125355869642884)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 7231862342004387381256) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803498022609030) (lf 3408255) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200129735) (lf 1130533258238197772) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925227) (lf 135249460641806) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 7822320286348798918672) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995961004) (lf 123156980039726) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 15838961772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549813) (lf 135251742343216) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 138550679928886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 1098979474550980664) (lf 6510256201) (lf 6510256201)) (node (lf 2072769) (lf 9002839861568947552294) (lf 2072769) (lf 2072769)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 105563719991326) (lf 2617548809) (lf 2617548809)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 133056612319460) (lf 7231916385199915925512) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42334217707533) (lf 85771570872336) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 9298077842039919706156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 6789140491931134230550) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 139647641436176) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1130512369127571492) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 127556637229126) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 7084324429206577840156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 7674737344151785357360) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 7046832137) (lf 9298113863140357341214) (lf 7046832137) (lf 7046832137)) (node (lf 12953575601) (lf 1130494775062216712) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 9076680864566774104072) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 7822194185559232315408) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015240155279) (lf 6715425586424339398702) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 828747553654112278) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 8560117995003019984918) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147957907) (lf 94568200896536) (lf 12147957907) (lf 12147957907)) (node (lf 134702591025317) (lf 7896107282434980642868) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433491) (lf 1130517866820010022) (lf 7852433491) (lf 7852433491)) (node (lf 16577798329) (lf 6789149506826970382372) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 9298023790048298139676) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 138551351017536) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 76974940848136) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 9002902928456405270596) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677860873) (lf 3211639) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416811) (lf 7084360466799689891884) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 1098963530357309448) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 9371756716550672252944) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 7822284274044454305838) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 11141341222) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 96768163708966) (lf 2007157) (lf 2007157))) (node (node (lf 954848893111255172) (lf 100065759117336) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 135802102669491) (lf 7822284278442500816950) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 1130531061630828592) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 8560181053094384680996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014031999119) (lf 116558702215196) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 7527082316872943042590) (lf 3691372583) (lf 3691372583)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 9002749773083725561864) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 5756068777307456864272) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577765) (lf 9298023798844391161900) (lf 130304007577765) (lf 130304007577765)) (node (lf 126458200121478) (lf 1130538755796418572) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726059) (lf 7674674275065304383502) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 7822338300747308433424) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944592) (lf 7896161322331974303790) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898083468) (lf 16846323828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664461525) (lf 127555697705016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 9298113876334496874550) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 1130512371275055172) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3195139) (lf 8707908129171172032550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 7046832167) (lf 109961766567966) (lf 7046832167) (lf 7046832167)) (node (lf 17114325175) (lf 139652339056726) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 8707655911099364409352) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 6420178585559972954128) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060967) (lf 1409068) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047094345) (lf 1130534357884059662) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 9076536757075279380502) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936828446616682632) (lf 7379400274593406222360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363464596172608782372) (lf 9371765743541136310324) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123159329734800) (lf 1071946881670430756) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783927) (lf 135253218738246) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910025) (lf 9371720694350722990108) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 9371864829330008408128) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 1044949473161969744) (lf 1826971) (lf 1826971)) (node (lf 3326231) (lf 8707800048277673082928) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1130504670667014152) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8560226073697495678984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 6641611572038928285712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 9297969756748374245422) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 1044920335768289302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 9076734915458884042774) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295670931) (lf 95667712540696) (lf 14295670931) (lf 14295670931)) (node (lf 16443154597) (lf 9298077846437966217268) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 1071947981182058534) (lf 16443416787) (lf 16443416787)) (node (lf 1908921) (lf 8707610890496253411364) (lf 1908921) (lf 1908921))) (node (node (lf 1279072873654468620) (lf 9371846795140289593372) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 78074452492296) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 9076734941847163109446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276696404100) (lf 10403020812) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 6789194529629104635916) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 7822239221555506102288) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477615) (lf 9371810776238875213870) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 16845766704) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329300533) (lf 114360350015526) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087519273092) (lf 7896071238244798824472) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 1130537658700693552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9335178535360133824700) (lf 9076843009546522525732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459926) (lf 9298122869240100470812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 1671244) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055)) (lf 3350935)))) (node (node (node (node (lf 80273610948740) (lf 3457357) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005338427527) (lf 9297969747952281223198) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523358271) (lf 1835104) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 7231871349203642138632) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 7526956208386795044880) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 7822320301741961707564) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 738675560569667598) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 107762206408726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 123154966773776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7717953587) (lf 117659421818926) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 1130494776941264932) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 135252279214136) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 6715326497336932417564) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054011318296) (lf 1130534361507938372) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3514795) (lf 7305739412282139934768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 3825606693) (lf 112160789856286) (lf 3825606693) (lf 3825606693)) (node (lf 9371810785588483047582) (lf 698136016694919176) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 7822131135164449013776) (lf 112710479093899) (lf 112710479093899)) (node (lf 91276186993368266130636814) (lf 116559775957036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614661) (lf 10403102742) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 8707610882799672016918) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248239752) (lf 7895909108658213191704) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740197) (lf 7822284277342989189172) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130538757407031332) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 134154378182736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416393367) (lf 9371729701549977747484) (lf 12416393367) (lf 12416393367)) (node (lf 864792845495992472) (lf 1572928) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1130537662458789992) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 9002893914660080746552) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 139648580960286) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512800755716) (lf 1130512367248523272) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 95667175669776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 7822239238048180518958) (lf 131403384938639) (lf 131403384938639)) (node (lf 1486246156249423882) (lf 1130534358420930582) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7986913395) (lf 107763145932836) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147957893) (lf 9297942723055982067736) (lf 12147957893) (lf 12147957893)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 8707655926492527198244) (lf 2072827) (lf 2072827))) (node (node (lf 12684861581) (lf 9298077833243826683932) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 138551887888456) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8559928836122088685576) (lf 16980386013) (lf 16980386013)) (lf 3391789))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 9371756731943835041836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468220762355195910) (lf 1130494775330652172) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 82472901722126) (lf 16577781927) (lf 16577781927))) (node (node (lf 711647915559436422) (lf 7379562399781945344016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288702993) (lf 8265042160611307880494) (lf 3288702993) (lf 3288702993)) (node (lf 121510062301381) (lf 16845930564) (lf 121510062301381) (lf 121510062301381)) (node (lf 13724904574675183108148) (lf 135251071254566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 112162400469046) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783983) (lf 7674638259462424887334) (lf 17114783983) (lf 17114783983))) (node (node (lf 3557138469) (lf 6420241643651337650206) (lf 3557138469) (lf 3557138469)) (node (lf 8389107757) (lf 116561923440716) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 108860778528776) (lf 17114603743) (lf 17114603743)) (lf 3473729)))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375686) (lf 100066161770526) (lf 126456052375686) (lf 126456052375686)) (node (lf 4228243487) (lf 139654889193596) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 1130500273023090702) (lf 7047028807) (lf 7047028807)) (node (lf 68726792429645) (lf 129752439291926) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 97316511015049) (lf 116557896908816) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 1130504672546062372) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826975031351) (lf 129755526299716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 7822131141761518780444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 7822320312737077985344) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 9076626843361478115376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 7046897701) (lf 1294366) (lf 7046897701) (lf 7046897701)) (node (lf 1441187619047702584) (lf 16845438984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 7305793433487435923464) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 6641602564839673528336) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510351) (lf 9298122878036193493036) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614601) (lf 747682760361295894) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 1728659) (lf 86871619387416) (lf 1728659) (lf 1728659)) (node (lf 16443154611) (lf 9298023803242437673012) (lf 16443154611) (lf 16443154611)) (node (lf 14430134419) (lf 1130504672680280102) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 135255768875116) (lf 2023669) (lf 2023669))) (node (node (lf 237595) (lf 9297969746852769595420) (lf 237595) (lf 237595)) (node (lf 516139) (lf 116561118134336) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 9003056044246666379320) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 112713432342661) (lf 1130531058946473992) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 9371729694952907980816) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 9371765740242601426990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128656552321162) (lf 11006148635) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577880275) (lf 129753378816036) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474309) (lf 9371756720948718764056) (lf 14295474309) (lf 14295474309)) (node (lf 93694038668630720082395158) (lf 117659824472116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 891809493645049904) (lf 7986667543) (lf 7986667543)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701))) (node (node (lf 10551960965571011592206) (lf 1277980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056363) (lf 9298113886230101524552) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 6493929528659879837704) (lf 14832803997) (lf 14832803997)) (lf 3391797))) (node (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 7822239236948668891180) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 1130511268005314572) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 108861181181966) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 105562780467216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524526737) (lf 7896125293534955274286) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 13959913552) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662517) (lf 114361021104176) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 1130531062167699512) (lf 5839167513) (lf 5839167513)) (node (lf 17114833121) (lf 7305739406784581795878) (lf 17114833121) (lf 17114833121))) (node (node (lf 99517413499013) (lf 9371720695450234617886) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 138552156323916) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 135249057988616) (lf 17114587295) (lf 17114587295)) (lf 3178821))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3162439) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125356406513796) (lf 9371729702649489375262) (lf 125356406513796) (lf 125356406513796)) (node (lf 16980091053) (lf 1736788) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 7305649318299359805448) (lf 15101321425) (lf 15101321425))) (node (node (lf 900803498022609028) (lf 3441023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 117661167575174) (lf 1071941932861472780) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449976939) (lf 6125057700878335901710) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318457409680) (lf 1425454) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707800064226900869260) (lf 16846258284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547861) (lf 107764488110136) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 1130537659237564472) (lf 6510256153) (lf 6510256153)) (node (lf 1843393) (lf 8560172046994641551398) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1122437) (lf 3342681) (lf 1122437) (lf 1122437)) (node (lf 7046750245) (lf 105563719991326) (lf 7046750245) (lf 7046750245)) (node (lf 12953575583) (lf 139652204838996) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 7822122127965194256400) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 7047028805) (lf 1044920335231418382) (lf 7047028805) (lf 7047028805)) (node (lf 130307900154029) (lf 7305649325995941199894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559501) (lf 9372080975723843518480) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864371) (lf 7896026217641687826484) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734856) (lf 1044925283906158628) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 129755660517446) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 7822338327135587500096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 8560181059691454447664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 7046897673) (lf 9371900839435329765406) (lf 7046897673) (lf 7046897673)) (node (lf 12953559217) (lf 792718755695558664) (lf 12953559217) (lf 12953559217)) (node (lf 16443547845) (lf 7674737322161552801800) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 94567664025616) (lf 112710479093893) (lf 112710479093893)) (node (lf 131404458762415) (lf 7084360467899201519662) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035209) (lf 1130504671606538262) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 8707691947592964833302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441555) (lf 94568200896536) (lf 14295441555) (lf 14295441555)) (node (lf 16443187381) (lf 109963242962996) (lf 16443187381) (lf 16443187381)) (node (lf 7852433477) (lf 1044926383417786406) (lf 7852433477) (lf 7852433477)) (node (lf 2007273) (lf 7231871364596804927524) (lf 2007273) (lf 2007273))) (node (node (lf 1269899) (lf 9371810766343270563868) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 139650862661696) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 6124949611188743929864) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 8560226106682844512324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 7379508371979579588652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964864197) (lf 1130537656016338952) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 7084369458605781860368) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719405) (lf 7896071250339426730030) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 16845684774) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415253) (lf 101166210285606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087519273106) (lf 7379562404179991855128) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1130533260654116912) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549869) (lf 9076689887159191650340) (lf 16980549869) (lf 16980549869))) (node (node (lf 122606218043535) (lf 9298113862040845713436) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575917) (lf 139651399532616) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8559964864919107715080) (lf 6510338135) (lf 6510338135)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109417990) (lf 98966650126366) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4362592311) (lf 1753174) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 9076536749378697986056) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 6346364587667236257808) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 9371810775139363586092) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1130485979371716622) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 90170020102166) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 16510050422) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 129754720993336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 138548666662936) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 9371900852629469298742) (lf 3825655861) (lf 3825655861)) (node (lf 12691792315561036808216) (lf 1130517868833275972) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3219847) (lf 9003056034351061729318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 109961766567966) (lf 3825524745) (lf 3825524745)) (node (lf 12819226783) (lf 139653010145376) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9076590792574226530312) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 7084261372214724771856) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 138550008840236) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416009) (lf 1130537656418992142) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 6494001593950499291158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638247921714299016) (lf 7526974227183351070744) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337380) (lf 7379562419573154644020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329702032) (lf 1098968479434702884) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781975) (lf 127557308317776) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 7527055294175667142684) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1130533264412213352) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 9002947953457562779696) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 3020251147) (lf 9298167906335885885470) (lf 3020251147) (lf 3020251147)) (node (lf 46734412161093) (lf 882790748243132424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 6715398548333900709904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 9371756733043346669614) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 1130531059885998102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017663150) (lf 91270471270436) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10537345157) (lf 7822203197156533583896) (lf 10537345157) (lf 10537345157)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 1130534359494672422) (lf 14832804037) (lf 14832804037)) (node (lf 135256306679992) (lf 9002758795676143108132) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1279072875734867994) (lf 112160655638556) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1564843) (lf 116561655005256) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 6051171642093026263048) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 8707908146763358076998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 7896017206044386557996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964839556) (lf 16845471756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911047) (lf 7674638245168773726220) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 100065222246416) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719377) (lf 7527172397661583638574) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 12349300792) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 127554489745446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7896107283534492270646) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1107982275759226928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902529118) (lf 6789194543922755797030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552459918) (lf 138548935098396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 138552156323916) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 96766150443016) (lf 6376054815) (lf 6376054815)) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 100067236438150) (lf 9371756724247253647390) (lf 100067236438150) (lf 100067236438150)) (node (lf 4228309039) (lf 139653010145376) (lf 4228309039) (lf 4228309039)) (node (lf 1594336947366314084) (lf 7305658325498614562824) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 13624270987) (lf 83572547584016) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 7896107278036934131756) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 747682759824424974) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 108861718052886) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 1179664) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282405043) (lf 9298122879135705120814) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 792723704772952100) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975260759) (lf 108864805060676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 7084261378811794538524) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 139650191573046) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7674674293757002055728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 9298077834343338311710) (lf 3288637449) (lf 3288637449)) (node (lf 1581121) (lf 698140414741495816) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 86871082516496) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 9298113870836938735660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 16845553686) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930401964) (lf 9002758787979561713686) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 7896071253637961613364) (lf 12416622771) (lf 12416622771)) (node (lf 16309199059) (lf 792724804284579878) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 135253889826896) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101715094462601) (lf 98966515908636) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 138551351017536) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1108013062084804712) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8560181064089500958776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 9372080983420424912926) (lf 11611234443) (lf 11611234443)) (node (lf 11953940565910847266820) (lf 936833943771676680) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047274535) (lf 82472767504396) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582788) (lf 8264925050528321617936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131404458745999) (lf 7896026214343152943150) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 1130537656955863062) (lf 15772262603) (lf 15772262603)) (node (lf 7986896979) (lf 108862657576996) (lf 7986896979) (lf 7986896979))) (node (node (lf 14295441541) (lf 7084360455804573614104) (lf 14295441541) (lf 14295441541)) (node (lf 65424767508503) (lf 139650057355316) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986667603) (lf 828759098861748272) (lf 7986667603) (lf 7986667603)) (node (lf 2089211) (lf 7231952429390097743908) (lf 2089211) (lf 2089211))) (node (node (lf 990895282651873420) (lf 9371864809538799108124) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 139651399532616) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989)) (lf 3457325))) (node (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307651620) (lf 7379517379178834346028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1468229558448218118) (lf 792718755963994124) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959))) (node (node (lf 783705509597364358) (lf 7527136352371890192400) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 109962840309806) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (node (lf 13724936101521842143284) (lf 101166881374256) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 30238650327059) (lf 112160387203096) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 7822338321638029361206) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 891813891691561016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114718399) (lf 8560081975002093977638) (lf 17114718399) (lf 17114718399))) (node (node (lf 29140078338053) (lf 7084324430306089467934) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107741) (lf 9298113888429124780108) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 114358336749576) (lf 15101321375) (lf 15101321375)) (lf 3506497)))) (node (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 100066161770526) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8523341871) (lf 117661971955796) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 9002758780282980319240) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 9371630615761105649680) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707655931444491223180) (lf 7822338316140471222316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 828747553117241358) (lf 4899528713) (lf 4899528713)) (node (lf 68726792233005) (lf 130851950936086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 9298113855443775946768) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 9372080992216517935150) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 882795697320525860) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086116386258998) (lf 130855037943876) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 7896107289032050409536) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 7305793455477668479024) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 138549069316126) (lf 7046733833) (lf 7046733833)) (node (lf 1441187619047702576) (lf 738675560167014408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 6715389541134645952528) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155303) (lf 138550008840236) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 1130494776001740822) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 9076590800270807924758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 9371810779537410097204) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130511269750145062) (lf 16309182611) (lf 16309182611)) (node (lf 16577896681) (lf 135255903092846) (lf 16577896681) (lf 16577896681))) (node (node (lf 253979) (lf 7822239228152575868956) (lf 253979) (lf 253979)) (node (lf 417835) (lf 9298113881832055013440) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 7674737355146901635140) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 8264925065921484406828) (lf 15771984011) (lf 15771984011)) (node (lf 125908377215173) (lf 1130533257969762312) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961376916589078724614) (lf 7084360451406527102992) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651726) (lf 7379562416274619760686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 11007123492) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 130852890460196) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670941) (lf 7084369463003828371480) (lf 14295670941) (lf 14295670941)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130512369932877872) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 9002839860469435924516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 138548935098396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 9371900862525073948744) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 6789077433839769534472) (lf 16980353229) (lf 16980353229)) (lf 3424565))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7896026213243641315372) (lf 97318390292621) (lf 97318390292621)) (node (lf 118210990497927) (lf 1130512367516958732) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 114358739402766) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 9298023783451228373008) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 112161863598126) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 16846028880) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576181) (lf 127555160834096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272585) (lf 1130533261190987832) (lf 6510272585) (lf 6510272585)) (node (lf 2089185) (lf 7674674288259443916838) (lf 2089185) (lf 2089185))) (node (node (lf 125906229502117) (lf 7084333437505344225310) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd961b2836b225545661609088a2af140423545618ac216e28aac65b08ed454e36487250c49454601f913486f70dd41bd83e0a29f12dc341486b8fda21aa8a6c871107a185a8a5c7330919452640786c3105a21628a3c08f023603da8a2c2ad0d85450e1b7821ca283007422b513f8d121b3289ec1b520f11c8e3d887bc8e3f09741f046138e46184c38f513b803a448a89cc66b211544de335821ca26b197c2ac8478a2670b0c8445131886644be2fe81eca25b1b54390512b851e09fc1f051298ffe2022892c80f224a19f2893c5a90a0544964168848a24718d42a384568ed71dac1f045758972431a2b9c5730b4e15d282cc05f20b1448629a8570870f014c2454385870a0f341c347cb8f961e8e43387a2a23f0034004819ca23b00240cf511b80ae086a88cc0590911445e2e891158be6182a820c05f20812cf60c385fb0ae129965398b3d07ea2992539c3eb07ca0f9c53941a5804a01f400780d08343069400881a0a227444c88a8edb04763c3288ac23f048e3b4a889cdf91be208f46f55111805e08024afc39d071e0e644af510f8272058a886c5d10c151aee00980b51fe91ade35d861b0d6d442e3a885cb014a42ac34f827910f61f5e42e87d6a21304e47fa42b9849a0ae2883c64b041144162a585b8a207023c06641ef87920f0c2fb81eea2030dac1b283e0a1ff10ac217821ea1fb10a41bf50fb8272067a87cc13902d143de04780f6a1eb023c06850f38b560f82800c1c3200216e2878c675043d428e21290a2a1df17442e9846e8fd70f043fd87eaa1db0d7c44387e390da1f8a0ebc1c103ad43ae2fb860aa1d3023c06750e78a6e1b8a872c80910c321c443050e3811e03d2870c33702c5437e3ba86c8a1bb095c00a50db884a112a86cc66308ed435e0258478a1ab0c5c1f050d3806a0592868c6710c49433e33890cd80a2086a437d0bf102d201e403886f0f31432e008801301e9432612a82d8903b21b440e50c7805611b2862c6250eb21b742dc50c3882210ea860c3e9087942fe4378806a17b42f485f8eef04423b6a85fc239045a3b3a85eced11dfe089c772475f8ea21d7a85dc04f00fd42e63a883f10ebd1b663ac86d8a16f18b42518454a16b1b34859c25507c11b6636c85b8a16342c408881031cfd42c672a810b1cc5035e09c816481a7034c00580d68f9310ac3e450af8bb2116428250ad837e10640b881de9047104441150ab87ea1a7c3b150a987d617042f390a78c0a10fc852c835106e1fda0f6c1c303d9428e12a82fb05bd073e3aa85db0e061db20b6c1bd039d059e0b3800d02d9428601480878c920d141034085810e0024042509f806a11a23c7c013002217ec07a478d800e1e3c3c6509d8d1e137284dc09309da034284ac05d212942663028773212f2204417501985f64062833c00120cd42562b5904aa12710c43bc50918c7a119a847c63f0d05423633b821aa1170db410e50898cd6086a843c31f07c142162ec8508a1071c2c3a75081897641fe334848aa0fb0c5c1c0507b806a05a2411c3eb087d1e463c888230b2141e609c81a28ef31d5c3bc5077806e005283ac5350b7141ce25b906ca0e3190c27f846e90a321bc4284cab995a32ac2dc506f8c9600dc2354805905a20123e3c8710f8d41b63348488a0d704ec1f0409b838e026a834c2bf05760f82833c5912062115a832c0a3014a26a2831c857104540e604b80f48f7740e43dd47c58cde19dc16d47978f8a18143cb8838a0c3004c0d35051a0a21eea82fc6bd05bd417632286b4a0b71a2436450598cee122282bc6750439415609c819ca0a7147c3054fdb8bae3f6a828c883105d413e0ae814b002941360a381570029412e339848ca09319dc2465037838240da823c677043d41162e9851f0a091e8640088670f4140d60e09034909b219c42650438ba614123ffc8710ffd410633b821ca07f21344338800a07b1ec441847d590ee1f5281dc875106140e64418872a057070481550378bc240d61fe81d6a0670fec80750318ffe21c44104fdd8bc23f72815c5e3205540be3ff8871108940b60e181c701e940ae20481d6a053407c813c6890d6540963ef886d10f1408e12a82daa043188431186c8a03f186430d86c88f4f1e9c43e501d813a1a5c807501b910221ca80cc3fb0895405e1d68fe2a02b0e24809c3d505c5404606381d6a01f0954150500d920e0bdc54c500b89b216e2804c755080e1abc3b64ff18ea23fc27f9c40f1fe5401e7fc843ca00b1fc43d8c8770f611eae7fc843a8f2b1fdc08a87950f55400e07881eea00305040f647dd90ee1f727ffc3171ffb09541ff83e09ff706f42e781ce9ff321d43f84ff786160a827fac1d7080205a27f9c31106bd3fc62e787608f93070c0c281ec8da3191c23646cf90de1f2207dc6cf0c3e1b4207cc0f9001e03ea41dc88b08761fe63cb87f88f171e2c41d86169fdf06240dd47db90ba1f6a3ecc8830fb13fb609c80149fd7070c0f7487590ee21d27f4c7ef1fcf220c3dd4fe591121f0e41b87c29103220c4404fe387f2112a7f0c3ff05393f7e44088830fdd3f760e080cb1fb710140eb41d188220fa40de82e9087e02843fb81d10f4f1e543db4443837a02840e88441822a1ec443b87a6876f110c1db84409fb306f42e183e9039d3f5e0df85eb0826077a7eac4d70a053f4e1ca840f0881) (ReplayFast.packedGroup 6 0x48c72c808b0042138c054878d08a6072409b854302c947fe8e5883f009e3a3c8ec898b035e1d3476941d990ee483c9088663097e47fc0ec8e8f23b23b4c0d7889aa423123c86c880d20c606a40d98e8f0ab616442a387471dc1483e2628ed4a3ff013c8ff520d90ee037c905c4bf1dad47f621683e0a3f7112418640df81be39da8f3d1350ab2479a8f5d0210e75037e76791fd23d647ec76c8877091e06e406f81d990ee123c76b91d91d1e4364406881303b144b63d88fd883b31d0c3a48ee3225a3b8206fc04f107e472c76b90d910161e8c0218e590116037c0ec90faa4130f1c0eb52078c5619f2902c6290cf947f676791fb10ee014c2478ed923fa06e441f91cb1db63964901d1cd09c620043f38518a4030d1c2a951ff80fa00340cf81a308563fac48988970bee160448a51fd90ee12e476a51fb9db608c476951f98cde12328fbc13b071147d621985fd1fd547ce2e98502a39b00848e6512d86b644b28f8c02b23df18f423551ed82163b428f5c6570cc63d928f4c42703d13ab62ac8eaca3cf20348318592a3cb2c0c0bc8ad2a3c701440405003a0063d6c7a2822d1ea147862d4860aa3bf01447fa4f678ab615747b351dd8fce20028edc3ab0709220e2fb81ea90ef475443b888317a2476676b855b1d1d475e2a886d0a3ab014c243516380a641fa43bc87700a6458a8dac5fd03e121de43b907f22c746d476c48779db2458c0298876a2c73b642438876a02b136404d4d239a4634942dc4f6188524052306c4550c1a11da441cf61009e458c00681a3033e10ac4418025005647627b0c88322c600948ea8ed89107013c7b0907f22c600ac4418ed89ec3475c0279163001a068c0cf842b1db200ac0128f6123b33b647f5859d0b5214145e58ed509c639628ebced922c600ac0128f6123ab01d448191cb9cee041472c4f61809e121c8e58f6509463d828b1c04f22c6020c0db8ed2a3a7024c278909ca3a321bc28d51cf895a3b6a8b1ced9239e013c2438e77236a3b5c0228bd10ab23b8c333808120ae03fc76790d90452202c76887a30246396404580e1054e0acc76f91631069473e027848710ee3b5c76d8bd10ab208c477190571d9d473627190b6a397126c2488f62a3930d2c2a951b78c8611aa8dac4991dad46ae33286830efe407a885c0ad0029442609c90fb0346438621590ab8bee3faa808c5d70802075a801d0031ea608a47a550038462090c7a14ff585863fce338821a9107128424c8f608f970acc3e5820e90ef12b424c8f6490e319dc245486d8b8605b2434c1c12211219e0e08ff488870fcc221485d8cb61b0a42bc3f52215210602b91b6907f00948da4837809a46aa41ac6650d0520b609d90e090571d4485541db837e076a0f0c1bf03c120a62f090108ecb1d443b241d3837a074a0e5c1bd039507360de81cc904b0e347f941e3837e078a0efc1bf03bd07760df81dc8ff710bc80147718ea61dc23b7c7530edd1d863a887608ec71d443b147738ea61dca3dcc7fb0f711fb641b88348f4b1fb43d2479d8fda1e7226ac82d09a9001e4168006903720b4412480f905a203a40ac85d10291f3e42e87ce8f5321743d447df90da1f7a3c9c8770f250f0643b83c08b37220c2cd47e191061f82409c85710d1094e43382528fcf219c40d479f90e21e7a30bc8410c2d1f4641f86168b3720a42cd47939056166a26ac81309a90f063f383c084a71f4412940078f26001a8e3c66f090945560229154a38b175c8755151893e4542873c75921cd436602590d8a033109480c508b80b6422a8e1c66b211d3f6e0e08fda8dc71d6437146958eb61a520f5c1c303d507c60e181f083d3070c0f4476d8eaa1db27f8c3f71fe1415e02d90568ad719cc2b5513980b644e28acc05722b1411e02f9046a013177c80451c189f211aa8dfc3d5079e0e028dec2d501f546ee29a856ca37305f400a51b7823a02028dac12300f946ce0728014a3631c0c3c451af867a0f82152c0510582086a14fc29f078e0a928d6c7330e9d46ae08e807ca353014c24651a380a6455e3378488a19f1a243584fff8c86455a3f4c30b1ffa0c323dbc4291ffd0b4e3db83c1106e1fa2166c051219e19c416682d32345469e02891428f9b1fb43e651a589b214228d1c21d06c30d841f0486b8bf2424a3d6c72110d61eb28d0c0510105415e1be9056904f209c0bd519f86de467633a8218a337087410d836120d11aee2f086baa333401421c51978db216e40a08540a32b017c8245105827a16e22a7c54f2209464e32a8476a1e3016c1be90f0a323156c23c518f86de41028c6c36d2081462e04985b8a313016424651438cea450a86fc68921bd45b634585b88acf06e48b645618ace15822b5c05d0ad6122a429c687107b1b0c30b885310e220f28c3c669230b014c24450998bd242628c1c6590d0e2196390914d10c9212e438884a90ab219c42a518184e218cc273836a8fcb220c3f283c0a2ff032c0b2517da2ca45528bdc06d0f3a1fb44088474a2f3188c3665177804e01fa8bac669097e12223e5c7cb01c145ce3998384a2e306cc041516f804e01f2413c7ad0fda209a8b6c027010545ae3998572a2d30acc8b3c47722cb03843d1880aa2c7186c36651618b5e16a42b6515f87aa0b628aec42306fe0f1422551578062455a8adc341066e0f821b5c6870d41)) (q (ReplayFast.packedGroup 6 0x4c4a991c42b030a07a2990c5fb030e07aa98fc5fb030e07b298ec42b032a07a298dc5c326264c6681e8604a62f11f426453158b5e16a42b8531387e602840e95311813a0364098530f8d161372986c3e705d24c32812ce0b1ed208cc7a64333a04a0cca170c64904110b7617083cf05b94c361268278a5ff1ce497f530b831606ea984c0c120554c1e7ef8770a60b09341758856a60707d4196530180ae085a97fc18d07054bf621085f10ee54bee21282ff08954be63228204a5df109497752ed87e6171437787b910fe4bb297bc13d0dbb1b742a0505f81b2417a97ac64504054bce04e8278a5e3030481b52ef85fe405a976c69f0b961d92415c5cb10554bae37792a2a5d3084487e4007800e185a973c4150ee14b961cc90c2902f108c40b52e387e21bbc3b052e1880a02fc0a1814f251e1684037801521ba4aec08e809aa5bf148c2e9860aa5b702ec96d52dd84aa0bf421882dea5b702bc00a52d989b24b5e28492d58a0a4b4e321846ca5a310ec967cff90ec54b362d78508a5973f6c01680b32593050c00a52a387e24a8c3b052c78fc61efa960c40525814b162fa860aa58708947bb52c18bae4a3a95fc3b308954aee05f92bb05414af695c829aa5770a6c0a792b98c8a081a95bc5350add4ad605f902aa567478428452878c3a4a1a958c343255f00cc10352ad81860a828f5c66d23d54aae21183a908954aa62fb87c8a53310bc94c52a788421dc47f281e0a54b19cc24252a3a04a0cc2950c69f13dd4a7e34f8aaca53b1c743b8427b865209ea2e2c3ed0b8a4a6e05381d2a53303b4855529781da0b7a94ad01f10694a4e3358218a52319cc8c2481589ba16e2274c87b102a13a2947c0bf03ad4a3614d82590d614a2e2a99289806a46da943c6230d613f8e21183a11fc54a160198200a50710840f18771250305bc38a8382a4ff27ec053899ea4fb18fc101527b8bae40d293cc5d703ad49de02e8486a4eb10a41b082e2a4e706cc87d52718c7e49be0148204a2c712fc8b14fed80aa3fb2936c13b064549ae02c91569d4f015c7535269805a442c0b552678fca1f4c13c51798c4245e2932c44507c1453e31e914ea49f192c92752478066491a931c5fb1fd51b6e36d8322a4c3192c01b9210a4bf086c3db821ca4bb00cc1a48201080a443a92dc0330c920d341035259806211a292bc56909194956325803708dd494e049909c8d231a44130525182720d0c0b4524f806e11b2926c4eb0b71451e1609146a49712d48e052498c7a13048e051d7806a475a8e0c031238148be31e922ea48f18fc922c343040d41ce02f9072a487017483652418c6e115291fc4c10d0548f626b8694a47719a43415239862e0e0a91bc05f233548d602d9212a46748c48cd8619040e081419a827d20d20f841b38216a4630a2419f8200a45f12dc235522d80320404915c03b22aa201e403806c852b0cfc14a52298c92081a913c31708520e0a912c59d0ae1488e1ff900ea443030c283521f809e06dc041521d80520144909521b8c7e081290cc5a70c15485e027807ca42b06cc03e4295852a0802909c66b0c7e484610e821b040e1edc102520f8c96081a906c3fb0896482e1e782a0a3ff00ac2618080a3db192c10251cb851608128c8c8770ab61e463c8880ca2eb013c0db807ca25300a410047cb8cba1f2a884c05100f9439e02984bf010140be02991749fe700ac26280808a1b013403e45078a0e16842864edf8ce2087a756c139236643ea753c2d51fe533762ad8eac981b10ac1c148778092464240cc6d522461c8440988028007000c73b4817874e112a36bc55b1d49183601084e30a32206440b87ff217e183230ac04522aa0abc8b246138cea086a307c31f21cd180e12e86248c033a9c28c40e3908a19f2046d12922a9010e2a8846e8007010c0228ed908e2000c0288877091e183c22684c90cd6086c10e82a706a2180407191a72272338466e8ee323b244d4046880d20c616342a391fe8c03010c23880031db201448f691cb107e06cc8ec8c0e81c721dc001804308e23b64028860f089a1324022848f0c02038c769855923ce06a40d78c0d1d1d180666e8ce100a219ac10e835104360a9c247808d01c71d04771408d8c02180c022865f226a1564405880d0f46215440980e301c21c84309808d0c2a1b5c2108793110a21743b94c0da2123032307c60f10ee3b542628eda8c1f010c0228ed908e2000c43b848f0cf619542648477217e210c3078877091e195433e862b0e923b82307c655008a11dc85f8843240a00ac028860f01fe47b48e5807d1dba140414980d30c86054c237460f8c1e090c769460f8caa011423b90bf1086481440588550fce014476f867d0a32183c313862b09be21747708edd054e1d9c10d8f678c3e1ac276fc0511dbe3fd47684ea78ca2205c3f38851108e1b0c307867c81231a4404882608f433d9c753404380863b5a229d02f0cf9010e00180512091000e73b8ecf1db2010c8f6845310ee123c3d084c51da23b5402290d90556202c3d180e1000620243ff912304523b4c8ffc74b1dc11e863d0822d1db51e860218ed08f1b18cc045802104e202ac3d0845488a721dc9058043217907662ad8ea281bf014c03e40a989c242da021ce771d9e037c9068ed910ee010c24790d9241e4844404879f0ffe12fc8ff81d900ee) (q (ReplayFast.packedGroup 6 0x19ac10e8009274633bc24786610cd60d4410e805b00720024820873f197208ec3a68cc48e7f07141e481c107ae0d5c39f874d035a1e443a38543186b0d3c0b5473f8e9a35da330c74d0cc219ac677848f0f3e4e342d685b30e7e30dc02d9057226608746348c6106a2196461a85550ada12dc9cc8c4f002e20643a38c64986b30d4335848d18a615648998c610cb2314c0229135101a204c39087470daa319239fc79f1896198433583c90b5a0f5c2d9816f19d20d441c78357208208746348c530ade002439f855b27460d3c5a84ce982de19843cf85ad0b6633a48208c530ade156c5bf4ce982de0f441eb8741070519863cf8661186e310c2d683d107ae16cc9ab8d130e8a15c41c48c69194f0d6c2ae8b7e8cc31e7c621866126ae344a330c79f038a070c3a29247036a31a461f866119d20d446a98c4f2402329c0118009033e15543a5881918c9354e0e281c1006a0e940b14ce98b5a16cc0e19055034201742b64cdf8e9a344a666c0372745329e3cf848f092634246294c819a0a4d5c3cf8c3b0f3e351c66f8ce90012015c6538ccd01fe04046728c80999b354c3cf8d471ade333466f8ce900be367424f8057194e349c00d81ad245647946d84ce99aa61e7c6a38d6f199a337c693801b035a00f42d685b3228636dc2b88ce91af61e64036848f093e21c46ce4d7ba17e45448248d9c99d31e7c6a38cdf038203fc6748ca7020204246408dad052613f40694d6f838a16b42d981c300b6415c9aa4cdf847e337a6a9c79f26ae35bc6a98d7a9adf312c6b78c5aa6af00cc9d14d1b9a36316c62182311895344e6898c3f1886088c6254ce58382071c6724d479a8e4d5c62d5379805a04b2653cca7047e32528f2c671058644fa666cccd047e32e269dc79f1875346e8f293789a27346c11d822f1a25346e69d82251a3535ee6bd823f1a35354e1238d529a8f4e946a382251a4d4e96119823f1a254de66bd82331a754d5e6218227187d4796123822f1a8d35be11e8247187d354e62d823b1a4d33be335937a99d3071c0e182c101e5339614980cc906f191414c82048f3f47943cf804f0386339482b866b26f6354c939479fa3ca1e7c41b8ce919cb33bc6724ce9a67a009c0e283c903820f442d283d70b6601443359377043a0e0c39f834f0aa605aa3cfccef19ca014441b8ce90f3e4de2677c83719de08a41118d6ea477132404051e5906e33bc680823d048635be66f933d19d120de0dc8836997b156c1ad8b7e996b0acc8f28a00906f20dc65a8d6f00a2013c65e8cc1045a08846669247197135be9b28cb5a67a20dc0e281c3196a013c0cf819d06e20db466f923b1add4cf601493a2a47716b42d98d531a1215b26a9c5ad0b66350625f856c9a1318e491d4837804e4cec6a98085091e350441b93a500a24e9c1ed83d1267a4d741718307052633f402980511a1231b40828c909aa7014c0288d41106e4e9c9d281231aa64cf666f8d6f99ca089c6804d5381fe4d7467e8cf7093234226a0d201274e4e949bb816f07b616b41e885b3009a014402982d9267a4d743a28577000635bc11093411a824d5c6a94d6f8b5a05bc2d9857707a20f6c16c8c9b1aba34dc6b48d6f05664d5e2af8b02a67b4cf46b193571a6d4e9e3229244a74b4d3c90053a3851a4be29d0c49708ed4e7e1718306a73b04949cdc02501014e660e281c700be00529cbc2c901f14e36160938ca72b44e433585ad0b66017c8a193938ae212329c8c5f103c14e3e00480fca3bb477422a538d838e070c02b80fca717173c1fb87629a9b35a41158d4ca7133fa421e4d09992231b467b8d0919ca022c32d9169808a45a2846c05f21194e1e8a185709b6334b411f8db0a70b229446180a712154e0e1208d3aa6bb19949ae53818d1219c41e883d70c724d74868872907054dfe9b28ce918da040c0868c91009a30ea9a7c6430056130c9a75365a6ca07140e3802700294df61d5818d0e660e0a9bdc6390d054de666f823519dd4dde0e281c7005600523cfc029267502ae3cf80aaa6eb08a46255373848235da669d13919a54dc637c86e2a6df090463d536d8362346a9aec63907ae16cc34486250e961d143715347a6ba33a49a38c5aa6cb4d749b28d00a6d709046bd536985d2231a9b2c74d26ca33a49a19367846e090468d536599d24d0c61f9363846a1d34625536180360064638535f8cca1b229aecce9048a30ea30ac08b0206185286fc66d21bd459e0229166a6b700d488753598d1243429abc2271a2d4d561b681a7231a15b2900c1c5038216942d981652402058a9a9c643269d07f60fe829aa6a3091c11f8d57248a345a9a7c4f708d54d361598d36a6970acc57c53498cd61a0a9a3c22b1a8d4d1627384ab08a94d0e019933a9a5f1d1c697478d89ce1e32427c27115392016427880508a9447e1b6911ea6834d0415782ab1a994d062db85ad0b4a16cc64b82ad19554cfe209843ca67b4cf411c822d1a254cf669382211a8d4cee0e281c700291e462ac879122694ce633b805f24c14cde32186410aa54cd62e090070ec54cce2fd8733033215c23f9c7e30fe54cc63ad868f0b714cbe2ee8097011e16e41e581d6a65b00b4815532b8322065c00a470f8bd21d4c0de85c30f251bfe37f870f0c49045e17a8065022d4ca621585fb033207b2993c4d1099619a424653258b86) (ReplayFast.packedGroup 6 0x1e9c7f853bb9fd6023c9a053b98bfa1f2281fc3e11fd602549a046a1a07e1a829dbc14902b600529dad005087d4a9e2ec92a6a7673fa421f53b19fd207829d7d32b03d94eb626c9340a2ff00b48bf53ab80b6086a9d4c0f505c54e9e1ea83c7069d4e960778014a743051400a5395899e13dc266500183da40040d1538d86361b8a9c1c34f270300cc102486b8e5621aa326c6ad03fe1a04384864ca3e3176422c91f10aa54dfe1fa85cf23da1e9c3b15373829200529b7c4d709b209829b6c25b05c54dae7978ed9044e3bb273bce791cee089c7405369806213429aed35d03ad4d9e30183e0a6cb00bc90d536380b213329b0c05704394d7601680d0a6af075c01690f4a6ab40141db485785ee215a858d0b11cb63bf40828e7aa6a7043c72d535186360f829a6c0dd03c14d261f082590c494d0e9c490aca68307b47f5805501ed4cd67f48438a65f00c423752ff8026068a971c04d191546a626891a909914b860288216a54f1164281529d866a0f8294dc5fd08661de2947c6c70c4949ce17888229a2f177468b526184b248f292bc40f200d49063fc843ca47f17bc0f0485787d620ac42b887f077a1fe421f523788560f82916c2590d29472e01791caa40305e42f781dea3e316bc28151ed8b9e4c4a8f2c2551fc146d66a6820500521342326c45b0c9945f61cf83b6a2a718948a582130701453e14f82a304aa0c2a8a5c7290e621892606c3171819451e3eb8278822f029408b513b82a24b82306c4910c1942663a99098990312cc6405107898e4d2287fc1c1265d42961f59334a09319dc91b4dc1808a45f235dc00b0d75321e02f8c869b6f19449024db185e24da26d4c03f2741368e21692fe8f1b040c3c64d9d8be24a9a6c4c3ef02d9361631e923e9a5b0fcc6964d138be2344a672c41b19c9326e1fb8c9a9b03015c8a34c7b80a631ea6bdc023248135de2e392e29ae719a48a74d6f895244ea6b4c66f24ad358e02792729abb10149474295805e0a526abc4272155354e32d82af0d0e1b0a414c1c110511fee0e187fa8087191c0214d4d806e47b269dc4c523e121c602f88709a6f00dc8834d2f88423f9c4408d2e9a67109c98f4d2f8be2344c0ef871502de15c2696c5cd2535349e2e6843d200a4a6a691d06f1ffe0a6a68fc1d7265a034268bc1d7011e413a689c4210ee133a61fb85cf0f6205b2672c5ed2539337e2e4931299b317c47f3888103be0d5c3b84c918b9a3242669c42b062e06141d18cc58e5a0e0a660c393076d32e62f7817303bd32c684b8770995742943024c9f830a10ac1bf4c9b8b9e074a64bc0350a9e4b4a64ac5e103ad324605181d2991710cc8da44ff89de13fc2dc4c878cee12342fd90ff03d932063168453227531ee25e939c852f191414b8204808700d40214c77898a461a638c04f027206cc0d14c6d80a219d49304c698d12319633786c898c331b40808c9098a700242444c4f8bfe1e22625c45909a130fe1578b06986f0abc578479f86b62b4a3cec4c126a51d1631684548cc312d41ebc4f720dd005e68280171a760f5c3308745048a08dc693864526ca0024922474587ae358c11f8d170c8a4d9400493508cc3198412382451aad19869b58d6287af18e41eb86670cc21a248a946618f3e30ec3a286611ad209046c046618f3e198461d874526ca201c02f8c3f186e1e7261fd3731ab930de24791c28f3b196c3cf86610e7e30ec3a28c3f00324d9401c937f08ee20443ce8c3700d930fe9b78c76986f198439f93650f3e30ec3a2880700ae017c61b8c4b048206ac66047458e8a0f5e1eb8c378f3e198439f8c3b26ca016c02a880726ba353461b8c9b0456325a61bd36500aa0f4402d83db05b24dfc61b9341269930de09588d4906f0e941d881a087af0f5c3cf8c3b0cd61d3440343d78e9a18e433093650012081c3cf8c3b07b60f441eb85b30706201c02b821905be1a2431286fd0dc5201e40393831a6d201e115822f1aad1cfe01788368cc31e7c3308c47187e1e7c9b146618cc2345c3a693668cc308ec11b874d1aad005e6828c81002e1e7c9ab8cde802f198400b8807186e1cfc02f93951b0208ec9a18d2c986f201c00b86610e2a30dc9d1800926851cfe00b88071b461e7c6778c530b6e4e342d285ad0b6632ac247866126ae4d84696873f047606b46698d80900f19ac7fa82c300b64e0410c473f8076321c6e08101100e44d200bd3570cd633bc9c68661002e415c3a2873f00be452c820473f891e1e7c2db85ad0b4a16cc6298c4b047632549b68c4e802f1cfc67785b70b5a16942d98c611a66005c2b68d231033156460740179a661964247866b00be12dc24693991a3e155400b88191a5d31862d6873f0cd633bc24786610b66070c11d801b18c2017c82084b7091a4e642aa8571031a447c6c48d730cb220643a38d8498c3198411d8cef091e4e343cf81c50b5a16cc0e1856d18a6318402d9139033e327c6bb8c7b035248b2630c79f19de314c330823b091e4e343a68c4a98a707040e3829318a6049c26580310a020352629c1c105263394069803109fa132a39fccef091e19ac9c6866106a2410410e82190012016c16193a30e7e30dc3a08d33196233646d481ad003648b49158c8b01fe3392627cd23245a31c2625ccc5193e35dc63d81ad245930de6968dc104761d146c0473f86a2)))) (q (q (ReplayFast.packedGroup 6 0xc4420c92c6907720ec672550f87d60e346bb950d9ff2430aa85c17921d954260c59507809a06ea9d7c5fb275d076e0b881daa9670fec21282fb296530166bb8c04a7f34fe41915505844e3932a81c7dd06594d3620f934caa0317ec89054ff885252d2a7ece5d22223b4a64fcc9f05824c8aa7dc3e5066153e6019829aa9ef0fac3b150c58ce643129d6c5a9275953d612683ed078153ce9968168a19f407c86746d98db21c4aa78c39b26aa3622a77c38d266953b620383e08fe70e343f954e58bb2142ca728508a9d7191435845978b2e05b2a74c013002203daa73c72b22411de63968778a9cb116429754e387de5276a4e8d88a9c300b40b146e18dc214f4191547b884251eaa6fc31f07010cbe188832ea7d310549f454dd897a01fa29fc53f0dc5536e72e8f0b02223bdaa6cd4cd0ee5033e009800d019d535e7f3888120bd535637785c725454fce1f493f2a9a71c0c80454d1a94e1e9c6bb54cf87364b0c6c454cd99d2221295fc427257d532e01280cea9930c741c148258e3a20923cac795076d531e1958ed8a98b13fc2a953f9a0420b8a9dec52d1cc51f8621693f88d2319a4312435d88564ef20edc4190fc23f9c1ae81db0416036416c4539849a104415a83c104160c3c64f45378a7214dc19142cf859e1a428aec18522b943b620d871d21da339288dd323030a446c64f54c38536530632294b6a97f084416c54bd805e52ee31f8206a9730aec8df54b78052081aa5acfe711024a041ea905ea967095480e88850f7a417aa58c733031a52be8b9908d0ae552b631f829ea95714bc76c47f38fe62092a54c7070df64a3a3f9c7f30871529e1f78f52a94b103c21e501d87ee173c3d888752039417e210905ea4031064900501d993640743b154a38a6a2cf2a50c17d0645527e01b920ea93b1ecc3ef832ca58f05e42f7835f258e077a3dfc7df0f7d526e006801100f9526638386248ecb173c1fb87651935525e150829d292b00bc9145493897a15baa22d4451e1952462d48504a8ab1c142ef948c8def04246f746f3a8aa1fba308c6f70c221bca13bc3e704ed4a3e362928ea91f00240b2548d880651643b6548b80660d3aa44c2df05b6015c8715487801e002406854858be210840ef548388061c442ed876c99b3108466c5481804a478a9c8c421272151fe217916f01e2013c0f4547d861a3bdaa3dc43d1fd25002a3cc66d26da0052974c47d099d1d7e12d80b5202909a6134875e832b065497446418c821acaa3bc05b05b94fa69f48772a8eb19143595473862e1c2437e91528e3f1d6c38f54718a6a51be2ec84590aa551b630f86b28497220412586bd25f9092e3a98419037e3f9c440939106b203643f2824b05bd51ae0ca818f002951a6a33805b05b10d6620d85f11a260d640ef53518eb24d42a33c2df05b219c410e50758bb241d2a32cdf91bda089c6f55463801203da348c0950d21518629e85b8a8bf0f9c21f537382be10040e0815110521aec9b954038856500aa2ecfdf19c94a062f884211fce2204940545b8d6e3c0291bc317246d51661a7864527054dbe9b783e0a8af009c0b254559102344aa29c415087d51462fd81f0a89f3fe421f544d884e3faa9dec5fb033207c28f6d3bd23d9512e11e8f768ecb1ee43b2511ba2360e0aa0ece131bfe08f470d4613a862184c1c15417a82e37c477382331e195016332941ca587401421e4f538b9205b27a1d427004a5012700ce011ea64b0c7154e019c0208cc11f8f42a893178c81582930ed9211e4268846a88f17241f4816ca88b089c7735443809a014416c54418a5a3bf2a1fc18925d150be1ff8335285d380670082271c211b2e33886caa87b028c0e6543b8b5202cc04d543987ee3242a1bc241048a08ac7c05435845238527fdc3f71ff550ce29d87270dfa4e327f2c4211fc950c618b837ea5c7013c971476590fe1d92a17c28507c150b60f680551fd550ae439942991023392781cee51cf60acc7815427804a01f2a12d423189a090c62e5423989235641238d64a843013c0ce541f9ab234e41178c48a83b199c3bc511b8cea446a87bc04d21ed506e3e188891a254f8e2f7842119ca05e49f15419a83208ec1178ecea83337b41118deaa82f505c118822f1bf1505e77782471bd9505619c83e0a82708f47675411862e1cb41c0540f809e068aa06c02505353f9612a82d92046036435e8fe52721502e0288612a07f17f481f540985be0b64338940780a20872a02c00f019d3b7e0288ede9fcb3f9497e54038e6606641c154018be242b29ffc5cb09ca1d8a8ced19d208e085c02d8572a7ef0c5c9eb87b70eb24fda9fec40f072a10f29fdc3eb0ec14fe639c8778a7ef0c5c3db84290eb6454a9fac66d0e7509e634b8278a7e74ed464853f18cea4a6a9f7c0a308814fb61e782a2a7d70fa464853e9a482222a9f3d0410ae54f960c5847f0ae54f8e7f281dea503344c94081dea7c3167c2d7850aa7bf1ec417b93dd8fe210fa9eac41527a9417e97e905f27214f6e3d38c9aa7b31d6c12c83e0a7af0ffc0ff8709069d4d362f8934ca7ab21cc43f93d399b249028dcc18323714f460268080a79f4ed47fd53cd9fd2077a9e5c30f0fc94f2620e81e0a78f21d43b153c5838a0c647fe53c38b9e0fdc9de816ca7831a049dfc7090e9d4e9607893a4a47f037420e923ea77b) (q (ReplayFast.packedGroup 6 0x578e1469474abb70d6c2af95daabc30d6c66355dfabbe314424f8d8cabbf124c2548c54abbb12746bc55db855a2b5aaecc72f0ad9575e24e84a71b191b4e33786d2abab1d6c3ac864b0c49574e318854709c211426cbc62d0c56365aae8d24f0a3e49528eec4e10c66477428e55cf808a464aae6c0512839427684e85b8ab97248c34f890e8e43156432f8720ab930ce4936449189221384319847700021152ae3c8c705e623f2ae2c34322213b3ea32823f04663b3a9bcc02726f1570e20985eb214d57063f895bf8f6221b2adec5f7084e07b2a4ac345292956ee1ff8ffd27b21b328b8c04f004e45c2adcc4d70a1156de026807ea8330a2c6a65365835a156c2c8518185164d9286bc66321ad20162738021100a46027afd4191da63b9c1128df083f7008c0fd4f579ebe151c7ab53cf87d64f3a983d3b51fb138ee20a85ed260e55824ffc5e913fe4b9a718ce310a8e38eaadac2231c3156ce1fe951cab6316bc2d08552ab5f2ad434f8bf4ab5b17cc95b55abab52241c288890eab53145c28a8bcc9f0725dc4a380a7126d3d367a68e0b1c72088c70e4f4d9f0608ec1178f4c9f073d741128f82ab4f090411d8f54996317a465855a58bb2154aad1c7332081523e008948ea75f109c9d7516da66e1ac43ad916cab433fecacfc72303bd567621785fd23ea566e0f6817d274955de3829576ab3319a424255978cfe1322acac5c31149564e351923c8e1b1aa4386876cab2310840f154818402080c0048619043945761d3915ca893101ca245411874a5042a1ec5cd28791aee0e086ba97c70fa45f152bb8246520229fc3ef10d90c86190853e9ad301746b4528387b6005c34b83c905413ab62f89282973b101495d496b80aa3ab24b3c96b173a161c4b3496b8b1616144b5558f88362b42ac1c3e92b05563611c82211f155626ac480d488c31184aa3558b882a10442078adcab13004c0b2558787e6074aab4c73b0e9d2f8e1f99568945728646728a2a97bb561c5f1857917b9561e2bf858518414f1e1f593c6ab0b003c00480d4ab074b0c0e955658c7a5592a1ad4351ef608ac7185435848250d27b8ce251ee208bc7c946478c8e11ba3d3c7a7105556062098cb8aa33016c87d50c1882643029e4c0dd27912e7e2bc8b9ea65f003c00480cca0a341443024e558cee18926e6c5eb0f5e1ec47f3883103c2042c3024dc5aa3237146e6810d1ca92416280932e91332264482554fa0ae15b237bc6f72a9e37340898e7eaaff08fc1128f8aaafb097c34a557b87d2429a2b5c56b03d555e61f9816caaef100c3b649ff93fe2222658ccb10c09298e17882f714c555d61e683c3069d55ce2f48415214d0346009800d01a155c62738e62aadf04f40b2556d8bc61db27adce011eb6359462482331a71508e20a90989eef3ddca11556b805a43a286dc3f921b555a61fb8a8caacf37bc77f82331dc948de0e19236a84b493c1458506920b24144494f77a84a09041228d7c9c6f38dc7bb5565806211b2ab1c3e903a555362df85bd174d54cea9982f92a9955861f594529133162c2c28898aabf16fc2de890caabb3c2c79782471bed347e2f1902b011e347a31dc63b0c7e0d3aaadc63d08d9556692a834ea86f232c46e82e9120127462e185bf0b7a27426e4cdc91c46044471a4d2787e6349a37fc4030dfe1db29a9d53b26a538dea1b8e37045a090c7094e37a86e386c1148e36aaaf177c2815555a1e215b205ec0bd0029554e322926eaaa3104c21f5549a0de5522aa7c6f7020e042c6fb49d58b82170c2df89d4aa9b22ac1799532a88b5114769554b9a9a55261a68552aa8f053400a40f3801600240795545a53610cc2b581eca6930ffc9a455438b82170c2de89e6a74300b49d055418c86119a997c643265d54fe01393a10105371608381031b8926ae1f483e707d626aa94ed29d2a7e398c0808df6aa7f04140848dc4aa7b014ca0ec0290101414682881dea53b39fc72a810f1b991bde73d86f71df947f601493d09eb70cfc94e4f4b8eae0c5c8fe49f793ee3d6c7a58227047e50727adc9f7048e08c4a0e4f4b9c0608cc7a249f793ee3d2c111823b28393d2e7c082251c6d27de7ad8f4b045e3822456c8ad13ed54eea9d8e63021a37daa9dc111022637129a9cefd26a637ba7bbd53b1ede3ddc1238e10aa7754ec71582311c4554ee119822f1f3154e61c581baaa5b015402b9430a89f17042df8a3685cf513c1734ef380a604ca52dc2af05563bca4ffc7ed0c0927de4fb89ff05d622ba173c2e714b60bd4468544f85f254b264ac3eb289e4fea4fac0c1192922b645689f505e222aa456c2e905ee22b2a9bc5eb082654d6302905103c154ce4fb82f5115d54c69c481e0aa5f17042df85bd17ed54b617682f3117524162c38904a5ff003c97f42e785de0b9c460505f91023f9c12a82fd0852417aa95c5dd1ab954a6008800902d5526637d9498aa4f34b4802945e856f0b9c15b5525854200cc95c42b7849a0ada97acd4d25ea4444283552386220fbca0087bf0659406e80d876286631b941985521862253d2a8fc18904220e121bac37520d154762ee81d6aa3701540cf421f80b6087a104cd3704121914281551186ee54423f9c40f0fe5546672d8def020239eaa31c00b28c5545e005800901e95456a4d940eaa2700a403e5511827e1b7e36f8322a58f) (ReplayFast.packedGroup 6 0x45d411681291ae1419e2ac8d548b2300a40438bd92bfe1642409c7550eae013c66d8cbf045a1564661858d0bfe11243c447219b2e1954043912510ed0a966cb86550b62168c2a9855f010e0144152906710ee203440991a70a8e366436a872106a20d5ca038d752c03186495851a78ab616ac23885b10ada00a4043919117b257fc3a750678b5611c42d885a30aa6365c152856d00a200a404383dd07a6469cafe8cdb199215642a38bd920ce57fe0d4807d068b04a41a250678ab2419c3c8434580521d543ab8525024a1e241d78344abfb01448ba836d023e04a4a3392e0a34f365c152855f0e9d3356043915503660f4c1ec8383191e0b0497042a58caa021c8d3867520ae57f443b8cc70486330c8ef82a519aa455464755fd8caa021c89255fb835e4642aeec6751b55576e0148343037251d6a4d81688de3021c33e44ab8c5a1b5433e88450ffe218425584510de251d462f55d7908a36da9cec805190536a685f8da8a2d333c41188ce69b5708bc6a4479f8f3e34fa62ccc591a911b2e3ad875705861b2a6cdcd7f048e317a650d5e31a0d324e0948084986f08cc6a846618eb61d64312455f9b36157c3308c370c7e20d404383dd07a6470c16d8af700c6241c177874d283d30de650852a8cc3157c330812119da08ac8e18ce68cc303fc31f8835010e30dc84781272386193c6858c9318de19846734c378c7e20d41e9808707ba0b7c6858c93186e33b2330c08b22d1157e31f80871b561cfcaf18661098e20d42af811f1a16324c676861518dd157e33080292976131c2af46619b56578c3308d9b8c7e1d6c3ac8d9a8cc331248e18c45045219826d5cdab0052131c93894bb1996157e8fe8085010200e402781a90b5611c431f8835010e0f741e985b10e82470c17183b10a5614bc2bb8ca10bfe157c8f38d7099970f741e58cca9b57496c6d5874118d536ae6338c510c7e11c4043875b0eb216ac2d185b10e2a154c2b685470ab22f646cdc67f0c4919863a68c4c810f19840438cfb093e30f2650c5b50b46578c8c0850a8a0716d42d185050e7e140a330c08700521984a5d949f1942575c6cf4ccb824a04a41504ca1810e1984a4f80292976328424a8d029943575c6c8479f846235d2330c087091e1e7c6508661196b57d48374ca1810e1e7c33080871b361e7c65095d4995b042c46a4ca187a60f74026805105b2013c6508ca51a86332c6af4ca187a60f7416c8ca1187e32fc6618ccb191d30fe2d583d307ba0b643ab80fb03e20f642d88c3f1aca327469c8d6b0cce0e242bb8cb4987f1d5c07d8cad193230fc6a74cad8eae03ec6658cad1a8b0ab45834ccb85562c1a650c49b1a891e7e043848f07ba0f2c3cf8085024a04a467d8ca1092a33d46a6934f054132860438d9b009a0144027879f091e0214092812919f60f741e58ca1199e49c4150934f09263322650cce719f60f4c1ee82d90eb61d642d583d90b6232846548c9d0c7e18943338665071215dc65995db195932861e983dd05b20f4c2d581f10eb61d641ec85b11a0618fc31286670cca0e242bb8cb51a151e7e1e98d9b009a013c02880870eb60f743ac83d9194232946a18ccb2bba367c31f939d0c4a0b646af866705560e243cf8daaabbb366c04380511a8608c4aee4ca1893a3282aeec08706865772650cca11a064e766cd806f00a2013424783dd07a618fc41a82e30a5e1e1c1854ca19b360f4c02685ab009e07c4028808707ba0f642d882d9273a340c3338665071215dc1d8855f1ad6327469c8cb51985157e1e983d9071216ac0f8855f197e08a4663455f8abe32641148ca08abf57ec69e8d551a9e157c1ab82af15ad57ee65a82291b054e761e983dd1b36013402882d900de1d6c3ac86250c7e07fc6b2901705cd366e247802901020f742da8d9b2bf64e7408f809a9b3700a424780811b3657ec9ce953f068957ee24780290106021c33095f3a93e05649274d9b810e123c2da85a3267a04a4091850920de198633084a10926366a330cd8d0932363a1a2c3dd0796080410386450541021eaf98cf5091e0d14043802900a6020c325949f02b215d21a2d5f32bd6123c2598d910c96527c8378e551a9257e466695f51b5e198431883451b6957e6af5864b1caa57de6a4822b1ac957d62da85a3199a50642844661896657acaf98d912baa19bc6d985ab0b461d6c2da83df0c9643146dc8e551a92193c247924f293e19846d78687068a57d46da4345868a3162afac543064a217a62cc22f1af9217e36a86f50f16217a043d5f32bd6123c62e8c51293e493c043862b0e16319a043d5f318a2192c72a8c452baa19bc63185ab0b461d6c2da83df218a31ac327848f006e57ac62e84ad18b21984afa8c5f109a1a1c3e886d518ce021c1188c4cabeb57543378c6320de137c6a682630cc20dac62f4d61988a08b46244d459ac208b46a255f3894e57ba3e6c7cd041d57c61ee85b5079654f463d80830252026c1508015028a0802af7d5eb1a0557b61ee85b5023e049404d953eabd718fc34855e989a2122272ac75b0eb23952a3ac699229949463ac87570cea0df439d514180664942646c75b0eaa3cf4646829928e912ae31684ab22811b4e3ad87570da51a463ad87590d214d1631686292bc6364a00cc0190c524d12af3c4e708a9578e3ad87552bc557963ad875718c9))) (q (ReplayFast.packedGroup 6 0x1af41e98e55236a352481182ad15fd038e000808719fe146434b80e306de2bc46cf8d9118ba18cc5ec8c7b273a1642578c63f2bd631542639271106a332c5788da486df038c000836f1b3e1d34000863f0eb61d6431286f19af219ac1178d4286df57ac68180e38002038c1b78d8d2bca36521b7c0e319fe0dbc3784861809e4852378c00119f61d6c3ab859118ca318a2c8c4bd2346342a1b7c67b0002021c031836f24b6369c2d185b1099a154c2c8436f81c6579468540e399fe19ec5e58c7f06de038c7bb4611a4b6361a071ccff17960dbc3288c7f01c6091c67840e38a3218a404380e318a2146431480870b4616c43ff8861054a30cc14591cb222219241928c670a8e18442a98c3886df1b2c63f86510a3218a404386f1108a1ffc676836f18ea31441528c9d186531d63ff85190c52021c1198d3f054a31d464ec28b2b891bc628c86290de131fe28c86290002021c2d185b117b236346af8db7108a1ffc43082a518fe0a2c92d91112a96369c19285470c2230e6228869f156930de3ff95d695e300a435e808707ba0f4cae693d11a86329417182b315e12f663508cec979733fc28c86970d962f2c0148053097a54f408f95f097972f2c1228c5086df16ac2d886772082017c8c6836f27252f2e67f86cb0a3218a434b8087100a2f2c1228c33292a319c32880870a8e12ac635822d231e31125e5c2e50cf63dda390c2a7055a423462246cb800233ea28cc0010a32368432295e31abe1b2c6cf872118aa00a41038243068635e2390c6cb1b3e578c1228d5e8d97578c6af86450eb61d643658c550456350c33586248d97357c8838d4304521d346bc4519abd614646d786452bc639546b28d49045631740148053097a54f4af682068a33328428c46a1897a04a4a9e45198a3239543229059097a1c8228ccced045a339a1a2c6a105490006000834488e71d6c33287570d9100063ad87590a32000431f86ca800314642398c3709c2138c00085030eae200c6d78c851796407c8e54bcb97962f6261bc0010a062fb25ecc75b07ba0f4c3ab86c901f619c416c4bcb800211c47538859005e2f6469c8245179631125ecc02f000211c4119822d18922f2e02681192475216663c822d18e9183602281050c19207e6548c9d045a326228ccd0b0002140c23984710a32021c2648bd290270464a1348038eb61d54a7545198eb61d6431f86250c7e021c3ad87550cd61ac42af851923963214271867f179514661ee83d305b614622afc4e117d914666a58d451acd11ce00085030eb61d542398d910c7e14643588d928a33200c6ca865b000214642398d911b1e140c0438bed0abe139442c8c7d101e023c86c84771a7e00e401f80490cd64d846288cc90232544c0c280f4900711cc6c8863f0eb61d64365c6650c49157e2398d910c7e00046c7850317da139463e91cb1ab6198432786650cd6365469f8687228914662398d910c7e00046c7808719461b2c40587e70abe14646ad91cb18f91b2e3ad875921b2455469f90d11b29157e3ad875710aa354c9af8d9488e7000428180870caa11cc65195cf101e21242af8d5b0d7248146c9451989ca041428c46b98eb61d54322828d0d71157e0438243048a35d462890a11b2e19f2239c655010e157c6ad8243048a08b46ba8c511a7e013485091431b2e366433e8843217e1564239455f8caa19ec0008471010e157c628803f2326203c42493450cf9157e014804d023a48ea248c28b024606921a2c00119fd0a9601095e68033211442187ff217e1242000d25b0abe00646c8800118ba021c6da85471ade1ff440190bf20c645449b28db9199e415c6a4822f0e8635f200cc6550002021c00c8c510466091469f8d5b0d96578c6ca8d931b6e210c85f915110ee366482b8cc88033496c0008655054a0d1400c879f8c8a4ac200cc0010caa0a941a2808700321e7c63382451ad91e7e2a38c810e8612ac635472198be09146b340198caa000400c8dbd18be35bc6d487fc803316c42d185530abe000423884cd00321c8461b8c668e43021c2c840198b62168c2a9855f08e2133404386cb0032319c2c8c54717b5006604385911b7e36dc42288430ffe42fc00c91551912360465745918caa32021a2cc4d24b632046c342a58caa157c0008087048e08c4622925b18a20e2c63385472bf630e482b874e8003496c2af8d030b62168c2a98029010e0f741e9865500020a9443b8cd7068a57f48ba8d51025208b46b643458002021c32a85b10b46154c152887719ae00a46c38231048635446b690570252477c8848cd51b7d0a96043880f10920a946c38231048635446b695e323be36f46db8dbe854b4ac41a195db0c8a332c9424001854a00041a28743010e195443b880f109216c423885ab02de15bc3ac83d30eae0f641bf873b0cda1644118822d1b0635646db95e31afd164669e8d3f0a8e57ea1a2c2a50b62168c2a99169068a32fc1168cc30252576a1a2c029010e0f741e9875722ea047c092812905b203ec1a28c75193234e430a8d4e868b08b46764001854a16c42d185530e4200042a38cc90f3e06dc8a04001854a1c842d584710b6215b42d185530052157c043874f19b615645ec800119920d148ba40018ab2021c2c88821103e1ffc85f9123000244d22c8c5ab08e216c42b680871026164266dccdb1aaa) (q (ReplayFast.packedGroup 6 0x42c884c51a0516461a295ef0a1e0004aea949f006e493c65a849102b245c4041804d00a230fc65f8cc70452330a1a2c503000257541a28ccd18be12446bf8d9b045e36bc3358d4a868b0004aea864b068a19ac3244345868a16446b29247283d164600095d5068a16441158d490482491c69e459187ba0f4c6248c4518ba199416d8d4518c50d1633d8001293e0d146b045038002192c2c885030da619b4308865d18a918466248c5d1caa184232ec4710da619b4287865c8cdb1b4c0008d4d0d2e0f741e5850305425754401881f0ce219b46cf8d5f045a350a336c0012baa207c33686711a9a1a5c1ee83cb0a060a8440186d3293e00dc3908847018602bc40c906e908f211c8ba80e2908f0f4c1ee82d90b560f642d881f10aee0e24423884f10b232b408582ab1166244c0bc8cbe90b33264647835b1965213e56982ef11d5211e1e983d9071234e46b88cbd1985207e0008d4d0d2e0f741e5850305420f4c39082df160e207c48b82ef19d9207e000808717a6527c6a680c3015e2066038846124a91c86000949f006e1c82401c0011a9a12e4a9e80c320dd1c860268119011e4e8403e46d38002353434b83dd0796140c15085912baa193ca4f80872bd6199433586d3098a34ec92780c302b20212369cc551892318c6228687055a452486c45038b22143c0008cb5283257d428184c518661b2e2728bec8a07000428795f524aa506465a949f07ba16d428186cb099e0474038809b08c11b2e2818001293e143cafa9255196a00dc24884cf02b2442407146b9a106527a281c0010a1e57d492a949f0c961d6c2da83df0b56168c86285028b23018c28780012baa164435c95f90d961976267865c8d9716ac2d886670cd615b4365822b1abe20646b846cb8b5616c42b68d4320ce303a35cc0010a1e124465a85912baa192c33f8063099e395462c459180c6143c33d85910cbb00043258cb50c934ac47bb45918cf6018c2878001293e192c2678e550b2250641a245918b56000432585a30eb616d41ef80630a1e19ec26790c50d2e527c28492550a07420c248c00108a3192c01b9244868b018c1ee83df07a63ddc1228f5a81c733c467382311a050006071850f0002018c36595eb068a134482c434580021b2caf583452bee0dbe1198ce6868b0d1436595eb0002018c071850f0a06021c1b78d911a92007431984e108aa1ff492d8db52bca36cc248865d08a112466548d4907ba0f4c2488db288a33644319850f00b211446d986870f161b546dc86732bd1114616486d286df00041b782331a7d0dbe07183450002143c28184e10466496c2c843458d9657ac000836f1b5e0d141198d4a868b0dbc36584511b76017c7fa834488a30dbc6c986cb2bd636bc328800108a2352c72a8649190236f2228c36f0d9657ac6d7823300010d161a286cb2bd600046b28d670466191472a8d38868b1b2caf5800101c6143c2818245100636ba000c0e30a1e140c00083452bd636341b7855f1b410dbe071850f0a06200a1a2c6cb068a11441b74611845a3112228c4511a0e038c28785030eb61d6432286b91caa189433786108a3319bc312445181c6143c28184511b26191435c8e5515e2356a228c0870ca2038c316867d108a1ffc8e6850f0a06341c39f86450d72395442c436f868a038c2878503010e1d6c1ee875907a6168c2d88daf1b22317439f86450d72320c72a86251aca138c6a4866f022236cc16d82ad15de234c23e807b15fa252c2be925b0aa62bea1a2c34506de340c67a845100a6395432490410cee12348d685ab0b6246349c3445181c613842878503010e1d6c3ac85a30b621144308866f0c4a192439085191aa11c8632b822d095635b2308cd4f045a35aa228cd0b01c61384314845119cd16462c88d5088a3195c11887590eb619bc312864901c6021c2288453216d1146043802108a6021c22885430a8e322430881232bb50dbe1a280e3010e1d6c3ac8c5d18c6314433786250c92319c1b784aba40a21143ff95d286df317432b8653188a31ac02f8ff522863dda1a2c0e3010e0d1462e8c510ca20dbc62484ab18662f648e644ab81c6314404391cb0c9230dc633449185c64d2a1b7c0e3068a31442708c5d0ca21af434b850f0a06021c1ee83d30eaa0b943908aff17fa207c16d8f7700b2450c92d8c6b18ce0d0c25586ef16950d16071850f0a06021c0148053068a18a41b7849109c2201440f884f108e192461b8c88903f0b9435e83dd07a60b7c8468aff055e207a248c2e500a61af41ee83d30922213c16f908d15e308b469f484f8232023c87492c900f91246172869707ba0f2c1508c7d09ca213a1b7ccf5010e038c287850315e219245e583450ca20dbc04380e3186e138431480290a1e140c42587ff06d647341318c8904021244091815101a530de61b95d297b31ffc1b74bcb8b4616c46ad8d6d09c21462578c3450052038c2878503040a211c145855f1ab5211e014820504c618a4071808715e231f42728db7108e0daa578c029040a098c328862901c6021c270836b10960dbe4229204868b00a40718687010e364431984e106de359457882052396098c1a28c8295e319246da80e31b22138428785030b23168c2d8851886df3644071850f0a06168c2d8836f0c9236d428cc5530a8e2fd21b7c08701c6143c2818bcd05ca) (ReplayFast.packedGroup 6 0xf741e5866d08e6296414e8db118c60bdc09288e29b63299c2bd8a6c94b31d6c3aa86390d6111ce000875b07ba0f2c3aa852308e6296431c84fd05361aca52cc00107ba16d41e583d30b460a742858db12912233417b8a58a06749247ad934f18c629c280dc39528f5401e013804f0272068c88b8168994f0c943a380270796168c2d88741194e013c0d98139221e01fc0b489f51a76154a653c74707a60f641c18fe90002329c8018ce2994f16c42d5857107b20f4c1c18cc71a7a329c6c55003865634326b3c0011ab234641958d6c98f318e43594c638002318c68c8c7904e6359a7f4c66b280d3e6680295609f033e647c0403f807e127c8f34fe384261b227cccf51044e3d44673823f0ace30f27c0c74d1a053dc6a7a87f09ebb3d44695c2391a0532163a1857098c700046428c631a553216137826d19093d6e00083dd07960a6c7ff8cc89ea300046714c7389462f4a631c27118e5317e0008c451882318c62f82ad04de29827a2c221046e311269cc0011a7234641128c489c73009c02781b300fd373620983e90b86074c3d88dcd27b932ce1cd8cb29c5b14d42a94e1ba4e63fa49a64e0b885209543db93c5038e4a0c01680152a5a52fa701c0371a9a488c9074dc18116370205ec0b1017937b605c910a9b874de400a80ad02c536fe32293589b7b003488e45918b222f326ddc51117a536d6ab38db51bf208ac7774db5848a08b46f64db387320bcc1db4daf8746489a6d5c2f9076d36a617b945e993310a464c4d9384aa364a6d3c0ed2645369605193bc9b4344b44184d9b84aa0bf416f4d9787ca365a63dcfe711023f5c63d92e69b330b9416f4d97873610f26cac3a52501364e21792969b1f17ec42c4d8d87d2211a52dc0d914b5360e17d829a8743108c1d04d81884a0bec8114d7f9dea3cfc1598e8494b7296c7814d71817e0a6a630c5e918c10e861d092389ad735ac7aa8f5d0482382a6b5cd6b1c7208dc7cd4d6bab4e08d47164d4fa006353c11a823904423e026a7cd4f0446512a698c3fd102d201631988049a43000469085471a6133261ee8cc89ac3030c2824d5f846e088411c8e1a9aa73d147a8822b1c05353e7b782271f31352e076835c9a8b4cd4ac04d438836426242cc0ed10b1342e80d92fc99b7138c2708e6699af3f742964cd5882210fa665cf192ae23cc2664c001053933161f9827103a5216e17d885a99873c8c2ad8e98997b0ff42254cb581da47d2659d5811fd24cfa657c5c307d2570a656c5c107d6570a654c40f2151110e2e18442994b00049084ca38856061491c4ca183ea0bcc7a84c9da54621fc1dd924099330c34a5a4c8f8a5a3cc2646c433263d322618b842d1989320e21993408f570fc43d58d76990340140b64c7f87d64ff263ec3170742108c1bf4c7b82de1c542b94c75906221d46bb4c6b885a5042630c5150c09316638a8c558bd24b9a61fc741253530e68168c61187530de17d9032986717cc2b64bd98be615ba5e5c42724c52dbe1d690da90b7109486447a590b61e940704afd885e4c7a57dc49f096612a47e04af18bf216e2577c493093a39024a5c4a71c9121762f5841920a1114e22982a490b310bc7f547a78f4e34b2427c42f03d9211e20a843c903f139478e481987ee1ec443a93ff1935200e37293c28f2302749ed938a8e4350d47b846f1804a4da2369d1cd0946114a1b0c36706c11ae609294268cbb1a2434682de8c9f186430f86b48c2319ac31e86828acf01442b342a58c660a92300c6011d2e157479646018ab6156475045918a222fb2281c5031e5e12747914503895a1264792449189223bfc11e8ef6892308e411a8f0c86ab1a1c42e4345898a18f441a4087806e00049cc933880030d1467f925b0002114400095d5010e493c26184c106aa35f462e84911b550d560008087249e130426195d506aa31341188c45092319d43a7435580025754043924f0982091c281874e810f0004aea949f064a021c2a183550986130425a8491189a35f46c38d790c5600fc30885031b15124600083550982130caea84910cea340c1238600892300041aa84c10d710f5e635855918a90d56000949f07960564aea864b1a9a0f741eb91c10542324c1aa84910b22420c0008d4d07ae0f741e5864b23820a8464982470002575433a8601846231122c8c1591926124462690830a0719d41198d3c86ab0004a4f83cb02b235341eb83dd0c9647041508c930a86575432780872bd619943338355189a35e46bf8d831b161a1c8a888091b0e18c436a914c86ab0f641e986670cd60e0428185ab0b6215b46228c6b18aa0d542ac8b6e8a0719ac33386f1045e00fc6aa81b10f2112466be8c5d2bba420a1a2c5910a060004aea8491068a19d43008ccd0cb90d1624883450b2219ec35c80008c930fdc803938a8c03352c1188d7e8aeb12e48ea43458b56000432583450aea16c4aea86490cea15b43ad875921a2303c3008da50ab2370a300c5910002192c1a285750a1e4954afa95d50c9219d42d585b10ada303c33687571836137c281949f010e1b4c153821317061c7464681110c011b4e9708b0705da3f8c5da466d9abe15646b846498a1e000492a95f50c9616443248d3904624ac46ac46498002164432592b10c9119763248d59046234e2324c22d048634f2308c6d5226a439437a4591868a))))) (q (q (q (ReplayFast.packedGroup 6 0x3492620c001188134a60008d289a33000468c453985d214e2800d42d20014d1633a9478a2a710a48a95307885251ca967c28d28494b1e1c895228fe70f943f952c3800250ba959c3a527ed48ce0009232a55b17f4aa252a3863e1b8a065c40920121abc065925b229d44bea7f87ee9b53104c6d44d87a25e361c8fa50fd863a05fc87e5297880e1abc95652918eaa53b2931d3c70fe1494621883e09ae310146b84f03a7220abc97e4e838a4a43aa73cc3112a150ab652d8f031d060ab473c4e138b9a560a6a9cd53044208dc7095245882653bc9005241871a0c44a7d523b8e0a4022657c3e9082617ac657843f020a4ec2911c5c31ae948561f49306a4230fbc648520fa7de4faa902c4290711479e1d594b0a3a30fa42e6816ca3773b3c3a68f5e9cb333a43f84c458a463fe2133c1bd0fde1fc43f287b104ce561a138c227188909b61368e6704e239641378e5aa36b33741dd94d4a35b0c44a6a51a78bd642b28d1c5c127f5464e1f492c3288d463e2f585c3087a560c3f787f7013a3f9c3f681e10c0a0364287812e9f37170464a4f559eaa0cac7cd45c58bd64f22169c2d30b894536292910c9edf354c71182251edd452684d85b881eb03d494e4ff98ba64aca767cecf28ca3bbc1128eda99bb35dc7fc8d968f4333743d05145831a45ca89ac3ef299d44962fc94e684e706bc6eb426d84e23b741368f0084e309cc1388ed0a2470e34963511da74a47d2885c6692311439648190c98a2e245a862d5cb118d430e296852f0982142a85bc2df26b20b62841caef1c79419e9c481de8a93003c0048548a0a317340519582a06710441749526a007104c17893b327913e0621790aa9ebb104c1f488851112222c3d887c30ff2074c9c88103087d097612e95929e5310542088b97196a2b6273ec5bf0a2a570a6dfc42f01da07a2641c5fd190536c62df84130d3e35e26cdc42f1aa9362e17490c28a9317dc8dc80e903d5113622685489b0f03947f64d5787fa355c93c47378a7a06442b847358e6e1cd43124d57ab7a34846ab4d7987d64b3c21f4d7587d202849ef95869adb09546cd82fd05b2403c6df829a8f4b1e943614d6787d232046c64d5ba6b6154a695c2f72ac1338e7f38fd694b300046768cc919c629646954d558bee42ac7f681ec9aa317d407d4d3f80f201cc00a4d3d8e6606342b944958caa18b424a867c9a6b008422b4d21811e00b47f64d1d9fd634361e181d699f70fe497d4cf58bee102493c932d215607b40478fec997f095481183c305391a2602c84868a331a2428c4cbb9e6e3a140848dfc994f1174063850498f317cc8dd4c678be614d4aec4c6382fe062405e4c5f8ce20b0c1b0821891271a2c04984dc8f97126c8e895ce8963493ca4f81590c9612c46538c631bea317c83784f11cc213ac791810f095e224c3e58135025a45647754c5f8362317a258cc6320de13ac27885b7006e192c95884b10b6e000499c941698c741bc26c949f0c96319ca9f805118c6014c77582311e49319e2db800118ee48743e58eea896300047918e611bea3c941228247021e08cc2588efb1e123bac9198057025a240a3e5c20b20de13ac2788037249e527c3258c790f96319c6538df5045e491c7844ca7a0de135ca4f864b0cd21894a1984848f97329c01c804f18c6014c0268f231cc23a5c7928e7d020a0d4c04588350f963ca2653c159010531e610584d90cf608c46338c632a8d319e958941698c7014c62fd2b11e11314608f93d0989b0e9483e4c498066484a5a1c05b03ca0de482a4b35966a37d42498df2966b12a424f8f16965f3d746764b29805611a2591c001164635e2593c0010aaa15642ad8d3524a232ea239c4731f023d4411e8cf0964708f4692479d871a5292336d2910add11ce7c08d030e8e11cc7a8900319e111ce7c08d0308e619b43a38741165e00041ec83cb069e16d42d585a30b622cd40158d3b1ae615b48b8879d164e1424591812327a2000a593c02b068a00041ee83cb07a604a492493d105464e7a591c5ab07a616c42b683d90702168c3058b228f3b16ac1e985a30e8e16c431e802b22e21d046b9856d07b22cbc1c0800107960d3c3ad87550eae1acc3ce860b0f120c049e8800316472d0c5948b230afe2c9a5a1cb431a7a57846c54b43844635541ab8cbe966b0f64681866d0e823e043a38b2f00020f2c1a785a30b62154c5ac8d21166a151c6c382231aa12cd66ba82231a7d2cbe1ec83d30cd6501c8b883828d232d7c538869f169519b66818f8100020f2c2d183d90b6219b46268c410e8e0d3c633832b0d2219ac341863d0aa631442a38b588d2300046208c4d04463112336cf810002338c11d8cf088e7340c2398f810cda1d1c2d185b10d2218f42a98b2f1ada359c6248d5b0a8e12a45a14b2f80022cd4626823518811a463ac875b106a1d5434886250cd62cbc7ad8c79283e3d6c1ee83d30cd60b6c62f8b35800208dc1208d1c965f577c5e9466d80020f2c1ec866c88e7340c7c0800107960f64239866d8e8e0d3a239cf811a0611cc02783cb0cda00ac69d81b300fe27d4887466d809e1d1c65385b10b46154c67a8d0d0a8e2d0c249906d19f511ce3aa87471f02329c1e983cb089616ac2d187570b6207b43a085710f12182c819855308e62cbc59b857b166911ce8b18b5d0b621d1c2d185530002) (ReplayFast.packedGroup 6 0x6c7908657007a3b8c118822d1e2a3c14850933d1e823cf40368f2d0d4202362558f3680db006c790803d1dc600ec79d822d1e0a4cf479e806d1cd20a943fe90bf005208c478a921f1d42195c43b406d807a3b8c01d8f3b045a3c1400d8f2100da048c41f8f2c80db00ec79d953d024608b4782403d8076089c79d403b807a3bd401d8ee30e9a088c78a4061811a3cfa01dc03b1bfa40bc796927100c200f477a801b1e42491c92d806d1e8215542b986350a8e435c027813910c2202496d87ff1a6a39a2036cf15007a3bd401d8dfd205e3cb4331927126960ffc030801b1e42344492d8f410a8e57ec7508c711ac646fc91b4061807637f400d8f21091e124c8c38f2c80770d1401d803d8cd6006c6878d1100c21554080803d1bfa0144a03802722c642242148601027206cc4308d6306e600544b58feb04b6169c2ce85a907c2026c0ea8dc32392035a01ec1011e6e006c7908d0f00c6007425280e11d4200f41aa8ee3248e312492d8f1500ae3d040d58cbb0c6a01b43cd87ff08aa13842718f3d0e7e39a21aac23b068b1d3478a40e1a2723c5433580e127550406030866b068a37f41aa84bb02010d561a28dfd00c21554438866b0203180489c810127550d160308555098e458c8b8860080c31d340308dfd1e2a0d1479680e121190d160308dfd1e2a19ac238834527563a840d581bb0ae625fa1a2c0611bfa040678a80e19a1e344411d82411dc63c14019921b29760afc19c8ffc80c301440139089054e01848b8813910c2123c25f801501fe039c79680891d0a01148b2847480c3014484482a70cd6501c2148d0f11263b8c0138f151d42489c1c181af063a00540448061091e131c25f8f371e5a01240708e8522b208d478240e180363c8423a8809101620343ff87a320c635ec07085150b25018601380510cd6501c18e80152112343c4498ee300363c848f180e71ada1e6423884930ae62d140fa8a968037343c01a801b1bfa018479681011e7618f426291d71e820d1477a866b1126441c2b380510436501c7718f371e2a020c8b88daf1a7a0cac24c860116890d160808f3b003637f426280611e5a082c025866322e23a84300849b1e0a36dc1a283551afe324c0dc847b1e2a20441a987cc8937040479d82211dc6491c9ad4101a1b2018479681011dc6126c40788490c5e123c32a867c89370404771801b1bfa43642618f37091e0184796865510ee126c7508e8510c2047411c8f048203040492d8f408203436424780611e5a19540808ea110ee203c42492068203192c00d8dfd21b2123c0308f2d0caa00d46878d110272013c0d990770112040477a807d040a081c92e80ff21ba0ce41f0837916864b8474282a722cd040611884511e29018600d8dfd18ee12e486c8f3a8037218c79d801b1dc6491c78a8d0f006a01847509235007501864318f3b00363b8c9238f150362018c687816f037608bc77a8c4900ae01841208f04807708bc77a401b90c63cec00d8f2d20e612c200dc01b10c63cec031849f046e089411d8f051dea3c548ac866b22723a146c28ea1197606b4080803a90c744cc43190d904663bd48bd8f2d0caa123c325922b2562495402d8f150a8657ec7504863a1b2116c11f8ee32562218a915d22b048a3c12915c0351a1e091c11f8f1524663b8a8bdcd0f267244ce11f8ee2a1b3436478a84511dc608fc1138dfd0ace3bd286cc035048e08f41188dfd1dc63bd49b4864b249e0564103489b8caa226c7964dc1847e37f244dc6570ca23bd479f805f1fe9218e1238f1490ab416477a4835896a44623ccd0591e591846426886286ab3a1463b8f2d0c7a131441a8f3f1e6e12648aa880b10aa0d5473481051b8218446bf43559e7e3ffc95d8f3d1afe0d5201dc03b00da1e6485f90d924563bd48998f3e8963089477a41019d0a00ec031866b00be361479686011976127c8bd40618012018c74291811cd2040425880610ae61804335889b1b0a04b2258d181274611c433484b7245e361492784b121094d6e1148f149fe73a9c79f4db7809a04747f948518056014c25c80809097091c6fe484390863c5200cc0190929210e11e8ee3267a3cf424791df1e7e1b0c26194191a9a36dc79b8e6904c62114272884b26b51b0e33d848f1e421b0c79684c90caa04a441f8ef523be3cfc4288f15047a3b8c99e8f3d1b6e210c85f887710c23a82428c0270372442241fc655044e08c47718f1500524cf48ba8f3d1d4221dc40487ff054a0d0c734828b22511b0e24784bd1e6e1b0c77a8657044e08c47718f15267a428479e84ab1e811b0e029862d23be423479f82a70ca21b4c33e8e69108620fc42886c30d0e06e479e8f150e7e08f477153898e520c7c1c15387881255b2686c1eb03d216746865379801a00240d15369805246829b2c4150bd253626b6c429078a0c7418f92db1ad94d7e1f48c80a60f0e949834b9d82a22e72653c5e1194d32ce1f28cb28b2336ec2c8533980024ce2624c00118912bbe24f8aeea6b718a41b5534d8942574a636c00118d948d60009234a4270004909514587564512430c02710c11cde2fd87369c5b17447164c89874a32228a0c1b52281126e24d95ce8e1b177c38641fb8c6e07ea90ec5f12b21224e000921c89e713cc449534b8c7e52da664c3cb1991498635392609a2b000468a4d258002)) (q (ReplayFast.packedGroup 6 0x4646217959b1f01462e93c802d0da710ac369808f2155461e690902a827f04fc8bdc05b0345218e3728862a2e310843a981bf1fce22041ac87e4874333a41d04cc58b9e1ebc4398cc52715214e2f8842107ca10fc3f788810ee61dc432c8f9b02021ba43768852a2cf0bec1d790da87431ef44428d13290a1c540b783a0a1af11749934f2d8ce6435a39ac7351e5945963d7882f10e6326c9ff8604a2b33f5c899c16f2249441e39983a0a1b31c2ca3850d7891a425402c8c8aa17f0c7c9b850a18e5e1c9c31250899d0a3faa83bc3e902f217bc83350738d561db2829c5350bfa15c2824c1872249211620888449e2b109c2fd8f15179540962f693e8907f07540ae8f371a42345c02c883ea02717ec99581f09fe7498c6cb40c7816a031c00a4f8d88b21484ad885049e83065c8274d7b9af615b264ec3eb0b8232748d14f3f8bd617041f584130c0a10fc08581e09b8703042f0814f0286370a3cdc38d0f353cf6990814f02863a1279dc5fb0a6a052c0ae8f3721fe4cac00a847f107d3cde2fd85350bba07040f58feb1a3a4cac1e9918a9e0b17ec74281eb1e0a3472796d32b2a013c862fd8bcb084e40ac78acd2103d93c16056932a9e0720ac174950c9deb1d5429a8703298a073a771c17f031237b2686ce851a193a86ad787629b87075c1e18e8503d234740c18dc323713a1607491b29cd34c8c6ff91b29cbf10bc9d281e899330eac64c4e1d9bfe10ac2ee81e91fd6063c2d48247209d37fe074931c9bfb37048fa4dc38b52091a6e0c0e91ad936de01a804308de190c9c34da3a26240ac69091f49b0b148c8754d7f89ae18926bdd1f524d64ab26b6c0e5209d34d62f9912086ab053c1aa4d1f8aba344a688c4730b71343e24284870c3200242354cdb80ba122265dc673223132967ed80b3018a366a63bc52b238931c659e856f0e5e446262fc02b00a601fa624c3e9073646646c44b4580f6061c59e874303752d0e1ca919293e734847ed489b862e500a43bc3170746368a3c8c45927861b948f895b10d2e1e4485748718dca1d8c431c69723e121561f5933e9097175c305484585e24fca421c55d1c7521062e99052907f17ec95b481f87f24352408cb0701ba28f2407d3a503e1202e7f388811e052016275910520f51f3635087a3a07a48423cdc3eb24ae4fea3ccc05920fd1e36aba9430848f37b4904809a8407080c1234745828637b2369c5f728d607b21dec4f72a8109ae2f485eb148d09961de826b04ca1b0e9da81d28d73070488246a18b7e3182331c4091a3d195e1f395728c5f40243c446158cce0062306c1230acf096c04d44b1802a058c0b480b32a3912ae01994ba893710140eb4495871e11ee18892ea88a709541714379879a404a1b9ce330452385a1aac5d30c1616a40a980c125aa31121a2c229046a37fa19fc3e52ae50cd6395929a85a3148409a42cd8bae4452152d025054a3e341128e4e854b08fc1138e1c852f10044fa42958e0651c2142c393087509861f29244848f336c72f42198732349a101cccb19b6207a100c5eb200504062e08d7881c314d489095a30add02a63a68db4811b300464889f280db108420c8b9880c34104aa7403d8bbe1db201dc37906e60f8200dc22b1dd9006601d8f3b00363c8425380191e7a018401e8dfc80c301b477a803b1e76343c6888245048e08fc7828f1501c23b8a01ec03d00763cec00d80611dc608e43618f0480c3006479e806d1dea014401e80611e7e00ec79d8d0f1a224cf439f86450052554c7828e69040e329414b8285048619dc78a8f2d25860d8430a92e105a23a12036c03b1e7608cc113822d1bfa3b8c99e8f0480c300ec79d80611e0a01b477a8233044e37f499e8ee280db0184782803b1e76343c688806d01c2477c6e08ee280c300ec79d8d0f1a2209141168239048637f477a8ee31e2a00a414b82cc803300ec79d801b1e4201847828245045a08e41218dfd1dea3b8c78a80191cd21e344028ff31d0900668508f4100a200f401d8f3b00363c846878d11052a0b3479f865100323cb425e808c803300ec79d865100363c8400c8f370d7206a40db854723223a8200cc03b1e76194400d80191e41018601e801b00763cec0308ef5046602a2030c03d003600ec79d80611dc608fc054c6c31bf9018601e806d00363c8401d8f3b0c5a343c0308ff51e7e1944919802f08a639a2036c03b1e763c54421884a80c300ec79d801b1e42343c688800f0012015c028805f1d0a37f479682471e2a48c4036828b04fa39a462f8061054901b69188201040a0cd430c861b20d208641308360807b006c790803b1e7618b46878d11007a37f400e8245048e08cc11f8f051e2a3bd4771806d01523cdc0708f3d0cfa21143ff8745054a137c734802f0516049ca43923281c3191414693a30406002c004833f066a466c834861f04c20d8410b40a982023cb401d8f3b048a3c14036801b1e42007431686d3092a39a442280e10ffe02a479e410180763cec1238f15048a3c14036823f1dc608cc77a801b1e4218b46878d1120920a543698e6881c300ec79d823f0e7e3b8a036c03b11363cea01ec03d1dea00ec79d806d1dc608f4080406d80da3cb401e8ef500763cec0708f05048604062b38f1481c35734014801b1e424aec42081291cd23a143068f3680db215401ec03b1e76) (q (ReplayFast.packedGroup 6 0xdac1438bb91fba17fc374943312ba178c81587052aee02cc84c495d8dd60dac1438bb90dd217ac7ee81c12a5e26144c4882f1fce17148568b0b25662e1a374c5eb1fba1ba43aa94f3027626444ae8587276a26224aec4130bd610140e0882f10723f9c3fc85c5215a365c5968acf085242ca374c4130bd6257437449898b0e181428a8bf892bb302c5ab8cdd18391ba6a97899312f625744c4851518e90a1e1b586eb0bd63f7420284210dd240ec29a85dd02be052c0ae849b0962313c0e78703050e0a4c2a98d2308fe31ec41786a1230625d28c3c5c10b7e2fba8c1c7ef105e365c3508b48a0771ba41b586eb1fba17fc62785e3205602cc81d94330e0a55dc84cd3b728921aac35286250e5e120c2b99187009e213281dd4f302763f740e084210bd6260481d9099105e20e47f387f92802365c5928ac90852481284cc6a10b0e2faa81dd00307ca2d4a630c59f0a7a126c06281688dd30dac3758fdd189e40ac0598ac7209e1ba45d5c5bf17492b1e5d7858712d11ba656386e9278e52140b7939101b210842f590990c0a1af441788811a2625a4571871502e215cc5b1805f1ec12ea62c38bae8d33014ca6e436b8dd6054c0a7836b0d3240ac0a180b32742309c2c28be68d33054c7ee952f183a05447ee869915c314545f8469982a617ac302883110ea2d5c6bb8c0a86d7053c0a986eb1fba1a641b5902b273e36dc0a180b3002a4e4c57085bd0b7e2fd2570c5eb0bfe1814a9b882f01b231ec029884d8a5a1bda1b5cfdd02a2098c5d58bef02a654bc570855517522d241b5810b10a50dae9c88d9d0f7a1f0c43a8889234653dc97e86d50dda1a1c1b5865910992ea62f594230c0a20bc418883910ea1fe45d44bab9fba054ca978421029e17ac2aa851518c2508ca9b882f106220e406c8fe718f621d43fc8fd702de2ea45aa83e5087a0e2c0a181bb00a6437499c80149753220468991a329ee215436a863119b2460a570c5eb01ba386c801953707ca14545a64699829e054c3758fdd2a9a1a64815939f1b6e050c0598ac7002a4e4c0c584210bd6181484c882f0d7a3f9c44093911a26036438a857300be0b745714ac78bd64f24374cba91fce466a34cc151029e054c7ee8263175617149c880d9158e095499c8bb70d321ccc1d5951f25911a665d5939101b61714a978ba5084214546309099105e20c444088751a26196459983f11aee1d843b18b650dda1ba434c91e2958f54bc5758ac715ca40ec5704bab8f7a3f9c43a882f0d422cc65d58ba71aee2cc27e9c51512e920fe2df8a308dd74b0c51e883f0dd626442c38c2696232e1c60592eb18391bae375932d189d1bae5da883f0bf64f6c37585e3205602cc99581ed03d603ec07b92b100b2015ca1987052aee1aac35282990c4a55d4397874d0cf121961f595728dd73f7441f93db26521bac43287f70fda1a845f5486590ca3f4c5888c7f15a921969f4894e8dd73f74375858712e91bae7ee883f2a5e1454a118c61105e220462a865910721fe4418887527b64ca42aa93ef1fa61bac56d83951b551bae1f587610ec631fc37586e70d3221927e9c2f124e63f4c5c253ef90721fe49f4895505f255829f4d27313054f7e1e7942d21b94f6e2fd842f1fd607b40c893a4a78f14545d253c39aee2eba519c5bd0b7e28ca9dac5bf17f14b0e7ee81512586289c51a8a550a2a16fc50993b3882a17a41f282f9214d4ec628a8a3098eb31d4302503b9aee40ec63053a1802a4f943a1930aa73f053c81580b3028600540c594490e921cf40dd80530ae54e760c08014a73302cc14d53938a1e56ac69f937188fe132a9b4d0dd07c14c2e00a8d3f26154d6e69985fb084e07b40c88bcb084e50b420280f7001612c29a1cd33130120fe2ee883f09354ce6059809b0b42126a975c39123594b5605993b6a5874aec0a79321191a17fc3a1950902860054047902b0f114aee0a79321030e15cc39b8b3d00b2167c00a808f09354ac6008800902d14ab60139474a4c7262c2c38c1ea40b09549484cf58426481238cc51f08b2132a129c2530fc91b0e1088f6086b310bc67a41f9827e0b620fbc3e90d85001e1f28415087e1fbc4408d131fce52143f887dd000d05de0628014800f0fb444092fd0cb23f9c38c8cd906b205dc19681f703f2001a911c4152445489e1d29226a4bb1aac35286248f2f17ac3cb85c4a4af40841914f5d8b9e3d746895245885e09540a781431cbe4e948dc943b1fd548ce1f781d2a463174c303851f1a211e7e17d825507f630dc3cf829aa457050c72f4b19882a2c6290fc50f0a114846426836a96df0ecc80c461785f62dba26ac4d50c2d48262e08605207620aa3ddc7bb1aed481ea4f850aa3c745c412987d08e471c8c992428984fa0a241f0483d8d9a4a6a34ec5f10826172c1f58d79192a10fc34e86990fde220497392fd0cb21b5441e4b93882a103c5c950878eb2421a525c4150826292a426c84d0fa1475e12b946a9f333e64a234a03882610445014ccb880a462a101c203199547262e9851f258911062208c9aa353132433991a8a37f10048c54b1988222c628d9d3a50ebd195e17b86569b9b33a44184cafa78a1edc0d146f5872a4d0a308c36b0c221bd2438c8710ec108061f58200820737346578103022254da8cdc82f0d41327e18b8c9e842f4c0410b805b23d1) (ReplayFast.packedGroup 6 0x335207ac96101ea14ec484850f0bfe27742e18b5317de1dec3558c1b082a44d48d186af2012301c4c0862f0dca529c0c38b3d262a1ecc2999557103a11325f7cb530b86145428792510a6a412460d8bef0f2230625f7c5c3082a44d45f78975299a316459e5051a9a2306229dc0f50a7624264ee85c3020628f2401c80328e114ee5a9896101ea17fc8a890510a761aae3bd84070a6a1aac0c389088a77170c964877b1816529c3d887f10dd22e1c2c3873308560d740cc933322d6261498a92250a7611f48a2937d0e02189492e83d5237a1a52828c5c320a24b262f4928b9b421812828c5c324a214d49999049183a2e1c207879b071a1b94828947117e1412629a933320922e0c4c0840f2269494660c922fa9a2301a8a8c0f513b925864b088f912c2439407a896122a256542f5860510621ec47ec88a4a2a303d44b088e122a242d4481858512214546452959511662464a6889110a6a4ccc475840f0dd244d43fb88970fda412430285e9123543262e181029af727642c289c892c335ec85a8cd712c142d629a85db080e1c0c0e79009251525866bd85ff12c214d429787890bf21cac892856d00ba455c435909381f241ce4088e7e9fef16f44ec4bd5a9a22f527a5c5710ada062c8ab4cddaa021cbc66e4f3fa49e0a7a638c1870bf631c24b0c5ff0bf603d44b08d7b97a616146034cd7a1922f4a660c5150f2d318601591b692c32584824818718c21e224b0c53512c21e244848c61880e1aaa4b0c72b1af524263c491b10bb6356a46fc1c528c118be395873d0c5d22c61e1829a89f713ec2dc4899806a05aa380c4070e0241ca3b6c93f0937161c521431f880e19fc3a3925d0ed90b2666080b7002903d618f815301e90a1e3ab825524a107ee0a7801481eb0c7c14380f51a7a06348a281fb0422423207ac31f02a20c7c143872b191a17e43ab8405038203d49f281fb279206040bb8fdd029e43741b5933901f210c484986c50a520b24358900e81eb3f7418f8287191a03d43bd849a8fc31c4c3a7449b921256ac96488b10bd61814418883910ea1fe446f885517060e34471431f850e126c18f433d8c3211ba18fc31f01ea0a1c2fc872b1e7e226218fc0f5050e0cf42ff8fdd0a5a226418f815b1e96415423f804f0f8f132c26787778d0211ba18fc1390bf210140e0907b256205a4935905502ee009c23e87e11fee0c7c3ab877727b242d2356c39311d114a630c8528867b0a1c395929b032e32ac0c884331b4617e43ab8405038217fc35693fd19ae1f1c337907b096e56ec19e83370e9d1f1e7ee94028d5b03d444c45298c3a186c19190b481eb0a1c07a81530937449439585f90a6a15b402e815f02ba10140a584b086b717aca9a40f5850e1dec143872b0bfe03d424d818b06b5126e143872b01ea15cc0fd805900a61ab482c92250bfe14a47ee849b0dee56a41458eed1bee089476c45299fba14a2356c2870e5617fc9f281fb06b706040bb8c8d0bf2053c0d9836b21ba3f7499c80f9212614b4164935283f71cac2fc92250ae214f49c940f5850e1cac2ff86ad1fba03d4ad4852906b63f742fc8e39213e3c640fd805d22ae1f8482a41fb9bee0064131856d1e46167c630915109360c944048d210f8e1bdc0fd93f686b71cac00c8fdd0bf248942b885731d32126c29e8c6120b249640bb8c891dda3c64029835b1bee06b4254896081eb0a1c91785f90e563cfc7ee813901ea41ec01a8f4b08de4154340847f009e133a07ac5f90e563cfc09c8757080a0704935805d033a05dc2168f4b27fe05a425f800b01e93d2e1d28f4aa4d72184265522f9fba17fc2964f3f8ae24b5463046ad850e1cac2fc929b245e3cfc655819722ae1ab279fd26b0ae51b368bc8f3f0d9948be143872b253617e421985ff22624ff43378cd7032e32ac39b8757080a07047ee9403008641ec01a922f0e9e0cdcadd54038e561cdc94d84330eae4ffc34084bf1fee188ca1986b10956453a9ffc4d1004e43740b4915b07c20cf43a753fd99561ab6356856c9fef134434090990a324a3c12c8ff6a4d74a6c9358c8aa793062c0c093c8a7ef0a2c76c53ef85e2254a9f4c09709b93d2e2168739080a07040ad8f4b2472095c9e9c19b032600529e4c177205540ee397903aa76b0c8c310821c850f0a1c48b539f9a7a41648a2539d882a20bc9e988389213247c2c28908916322c42c288b491370e9444d52d58ae6489423f92d50935237e47d88ff1aee237a9c9c177093548962cf92248d5b167c24d46a78d5a1a9c3124cc199820052964c5c10b7a247a903d2b9240d4b0e20a8d96a40b52eca4f84cca3c714bc64bc505192e14228d1c51517d9466e0009414a307026c98a84db214142ce20a841f2b1d32ae0598caaa13319fc3408624a0771c9c39e8992901f10bc40750238a7615c2588cb1116ad3cfe19193d88d57540435581ce9b5f17042de8c0899bb14d4a4c90a108c65692660d0dd20291aae35586a5214132ae062932a98eb168404d4acfa0b249ac8114989a70e1aac35290a1131218924c9d25d270d262629d86e292bb0e4c1068f7a90fb0be4660479d831a36ba375c87310fa21fc7f387ed0ff23cfa374c3e50f390dae0c5939c82ef02cc0bb42878dd63f741b5828717721ba40af899112ba16fc5f8495d882617ac5f88b570a2a32ac6cb46e98dd6)))) (q (q (ReplayFast.packedGroup 6 0x151c7bd4647a88a13ee27d8231282513ee76d82231ddd1306015864686433b64190823d04463e2a190cfbb044e3dfa13ed2430ad9076e9c5876303370fc44dd40e181ea1e041fd819b04aa459c17d842501c2422ca8b81db2912438c80f805900aa081c2b990df0539076e17d825507f64af461b40e181ea066c13e80ef01c240642fd81c3084a0bec8b382550f020fec1d487430dc215b40f693af00c203246c08c370f3e408428c40e184fa066c07a80e104aa0bec07880ef0bfe14b48d190191a660fec3a693af1dfa1bc4a9d95130535066e0cd80f9033603d469994630a1a066c07a842706420fec0ed844b28c653a421385fb03860fec1d483af0e9a4ebc9dd93df012e4d4c59786e109f60a820edc19b28c6076c19085ff0a5a43a49a94321833603d4190804d01f2518c699807c864303d4224819b01c21e0407d80f928c64ca48ce832124c2505c7af8681213250cc10343218bfe14b48d1935a8337038407a8781033603ec260869524c2193469983b323ce01cc03c919d0592051442687470e820c8484c484d9a9e48a43a78715147a306c4088d9c8c9b03d43c080fb0d2a4984260819b01c2076c1fd92ab2936467413e94211cee07cca8980530ae6428432690728d2b13040cd80e103b617fc29691a30d2a1d0426284bf24d615ca34ac52d0d2a479c8ce928c8d2b3d0c85844c181ea1e0407d869524c2066c07083fb255646746e28db5015213047af4695833617fc42644c1a97a50cc84c427d979603d20cdc0e101ea0fec22484450336479c8ce84c100e601e413e82c9038a060473b813b24c909f62ff852d23463c2c67e8eed044608c476c8f2f04fa466c9a544c18336479c8ce80f5088a11241fd81bb0316505c7af827d051612ac61c919a8337066c26080272211130607a84490982066c43091728337130439980f5088a112407087810bfe03ec34a908d1b0645ac88984cd099e064c0cd8037059214b234ad4df282e3d7c84c828b24c214b494e44c181ea2f2c07087810bfe4674260949b01f6508473b828d04fa0a2ca8980530ae61d0434a84c90a5a4f842b7859d0b52142a34ac5730c964284930869524aa16a495b4e7781ea2f2c07090c30ae61d0473b50c3897e39de4088e768983467407a844901c217fca0b8f5f0e820a34145929d0a5a130425d93e122c215b42ce90c2a147143c1ad5073947a26045a98c1b13ba4b1c5c14f678c323d9a070d0a3273e0382816c5b30dc1038607a81db08e641cc85183fb05f6109442d80e1076634cc8b382550f02432c92b8057276a40b41f0525785f6360494a8e369a871d3c30e86210d05216e12a9443010200a4a0640e1a73e216c21282fb22ce09543c09467031654a46a185ad01c1428e07a9073084a0bec8b3825507f617fc042908b08964aac3a190a30a5e4d4c05482d52911428e12a81c30bf61b84567856ca117428c42d867120320ea43a1908b27cd41ce07a907324ae4b3a9fed5bf0f794d6e7858df7045e3bb2967c5ff0a5e4d6c967808520e603d49a980c9016e4ebc07c535ba6b603d4967808507521d348ce8db4a59f41cc23980f50bfe11249ad8cd70a5e4b3a9bed3e10ad94b3e04280f51e1633f46fb92cf0a6a176407c94630bf6402c9d752cfa59e08ec76c535b810a17fc29895ab1bee3c2c0d8806912e541ce2ff852f01ea2f2c66b9072a66b3c2c0d88df6a51b3cbc776822d1df9495e69980f8a0d707148355093a51a0a7a0edc0f50f0a076a4bcc5c10b7e25e26e3cdcb045a371a6a1c42507f6428c42d8d432042407c38f90d09a87109412a94672146004492b4cab88be1332159ce291c3208b472641db9fba468c0ed815f2a5e03d48b382b3075e0fec0a892ab0896109c9be8d4285673f742ff852d234603d40ed91670f0203ec7998cff02b60544222815f2a5e070465580b304fe4ebc40f80f9233a39fc77682b31a8725349ad8a00995703d48b383fb03ae167c2ce8d43195603e26a1d339253a4edc0278d1780a615ba655c0f507f6075c2ce83af1e1607b44308df703624cd2482c4cd240a241414e479f8542191414d41db9fba070407a878107f617fc655909304aa0bec212901925560e2c1d991a30a5a33fc1f0830f1a2e076c0a5879f06464084a4441db8bd654bc302882f29ae26142c381db171d345e1fd893f1a86161c35e90a31b02290c02b8d16a7ef08440cd91729a872904a278d428dc316c437083e09a87350c5c15093995617fc8d1852d21254e4e00a817701354d6e2f58605105e3f9c9ad537da34628f48c38796a673095c99c535ba15a2b4a9a1c51515fd499600083fb04fa49926c1d08d0cd64eac8b5421fa08e1d04335821f0ae532ae07a83fb0bf6109c69981ed285a32ac0c884b100664d0c12a8d82a6874d6c07a5335a68603d24e2c3f107de2712999c4b3094e38fa96ac41305e24cd42e252518bf6061c40740f581ea2ed28dec4c90056133a8a8c40f0822233a07ac0f5122d44b63398667099d42d629a856d00ba4482824c16127492886a198535290642d492e847d2bb1040e20a840f144103d68a885c3020603d451e4cd5882a104458540f5a2a203d444d896110fa2e0a62cc40f08222b4a5f7c3951705258689687f0903b3d4c60346ab863e1d3a317c5df0dfd14ee28a89ce8a670e6421e40f5922e03d45da444d85e2) (q (ReplayFast.packedGroup 6 0x2774a958b1089d3107c2f487bd2802077c5c1816f055d0bae96d80770269006e79482eb0b32006c0528b09015316fc274401b85d6006c0708f2901ea1e04054459985d6006c0708a5c85d7006c79480f505d616643c08f33260a30c2799c78101c22b022ccc2eb0f022492175c0e10b7e17a4302883110ea16643cb90730bf62ab42df860510661ea417580a51e651666491882b118d02a62cc88da8037419c07a80a9147a2f2c9948121023a006a054cf8d015242fc79d8f74a17f419c51e40a981523dd6588898081533e3407a8f2920ce28f421385fb03da2f2c072932b00ee4ca429a8f750152112c1fd8aad13ba1e9c60c50778bd22902839ca53105627ea833cb070b7e17ac302882f1fce03d420e81df02de26048568b83055f1ccc1d494ae85573bf415782aa930b2614819c58b17ad401e43a8c19159b20ac556419b87ee066a155c0d905563bf2349c69309b90aae1558acc9f1b2f4c2c589809c0b38142b64f33822a0364a264f298f0a03d2782c80b14791a4e34983e080374c0400d844926b5360e28a889c843f360c10f4edfa1ba4e4a6dbc41920ed361e2ec8f8c98f70e6c8da4c5fa346245a604c3492335207e211881e8207104c0814bf181c2303a570c729217d288625c8c5e90270134409453987ce14e2133c3f304cd281e209906691ab06cc80346b587ee570223dc411082a104c503431f8822104c502425f881e3ca207ac0f50b222fb44c08bb508f603d412f8a3d0bfe30643c483eb082617ac18f89dd162244940af816f16a60e6c833431f9032161c3de9159180d097e07a8515122e03d423d8bb50a1e1dec4c08a3d18362c1c2f588d513ba178c204831f155a48a43f785871fce31ec6038fd7272211fc29a81cf02ba052c0b780d9002a4cdc6f6918304be1ad218fc4090bc640ec51083e516a6057ca1995771b6e497418f93169443306c07d901b0b0e2e0c60385350e06073c85f831f24ba1d3c23e90730cf123562df935f22f92076570891a88f72fb440e80f50a2a2ed423d80e111aa246429488c288f7207407a8bb5144231d49948f3b08f62e0c60c8b5325d6301a23dc5bf08f528862df8a2113ba2c1c60c83e90822206489a87f124c928864a68983126210441f588190fe20bb421f481d976a3c144c0877b19aa16fc2fd89dd160e0fa4819913524ca2ab45a987f114421ec440e497d872a25f2588c587180d2c2e6968a8e81eb03d458349af8b8616fc4d740f581ea16fc5f640f5976a260407a8b0b147921561cf8854961717ac30288390ff245f2294c4110a51096612b825909b92b360998f331dbe3bb22ccc8bb11a62c4446e44e9a41220ac34f859909d12b16174894685a7093416940f597da2fc45da926b01ea2b145668a5d16162c24588c5e924112b362df8acd1622361c30285e92186246a588c411233a2c42566cc1d25922aba562c0f5176a2fc49358acd129a297458488571056235443f8c750ff24ca462c8ac4959b03d45da8bf124d62b3460c8c09224d361e418883910ea1fe441592731185302621985fb18ea47d4a1680e5209e161c5548b4f07363c0a566c411128a260c294c2e90d3e040207acbb517e249ac07a952b265214a4ac58b10958b365c5628c7f15992c469948c750b7e11ec3668b110bd2181441c87f91b2e31fc59246cd8b0e3022294c0f51aba168c20280bf265231d40e18433226247d46c38335032200cc01a85290d9a424c30f81210d62080a963c5e9256f3734302526b960e26044ee84110b7e0fa489a896124cb104421e83951706226c5a9517d85da45f25f8cf0517e148a620892b697e31dec5da85fb24ca2be491489cf0b862fc49648a9ca453273c20885c3245149963bd8bb524d616fc93285bf258e269c4f092c987ce0ba4ab952c78b7e40cc9648ab0a56f0ba4a2f526b8b7e1dec5da85fb19aa48a2932c9b125922c2a914c98113ba44d491492578bd2306a914c60510622d4c3d88a21233f511c603497d87d2529223dc983233a31d4994847b12c7258c1c6895888f7258c4ac847b12f93c162fd87551e09362e1f38d8a9e070fac781519d9b8217742fd8f370172347263ac5fb029231d405c80ad1d0a4cac0f54c758bf605240ad8d0d26563a1463a4f058bc640ac9969127015a3c1499586b90a7a13cc9c3873d0ae10b4e1f981bd06220b4a432c5c110c9449e48b91a301c20b9c07085ff06125102878c90b0d3e230a63acfeb079e31d468e50e989b655f2861cc1d1562215c5f8505381462a8a4e2c9ab138a299239cc7430ae51b863708af08333066439c90529eaf3d5c6da508ba3ce4672839d08d233e0db42b94815902a3b627c2c02b08dd1cbe23e867f0e5d038607089169eff505c8478f5e9ef71b7c9b44f75a08e5552397c72f0cf1348e8378d2305392056ac68f75044e3eaa3b4c7690d4a20527abd51321792bc63ab8af09e8f18e4a564f438b3a449a746ce37211a133a00dcdf700363bf2083ce8d1f2e041c71a4e77829605da718c257013538560278053256d3816878856e9b0314545a44cfd85421e7c3584c39926e30de2c389e4965f3e842548e28909b010c26644c18992130426746959db21a5471a82251efd1a5611d95b48c9b193434a884d044638542a38e1e909b38342a38e048d2b08ec1178f4f0a8e3d1a326cf570c9a0894718464d9f0a) (ReplayFast.packedGroup 6 0x1c44a38535f8bbe33129a5c07b0a4204b298bd0950e9d33ae1828ceaa6031aa43174cc5862e3312979c07b037531c66389320a16f0f5418d90b6a25f44bc21e52eb8fba1fc46c54b9d85fa09545ce4da585fa09546d24d0d817e3a1468681831dbd20ee20a883aa5a31d9ca2c4ee387563b8c0dd52cf831a06ea0fbc5cd03ed4b261799526a3330fa48cc51b587d246d48e852ab87321eaa6d2cda71b491de62e592d0885b10b43bc529180de0052782c14502aa0052396c72d08620bf412a938907064a3c1e2831d1e0949aea15882aa4cb0b9409a4ac5958a25ba142c2f9050948e696d829ea3af10441768284a36b10543d787b110164f728d1c3c704b64d72447c88f090937b66f681d6a333529c1cc9198a2471c748914f7188220e341888f711b15466e17e900ea30748044c5517d871a24aa841d25505453f1e7e384a91c993bce24491191de5223e344888e92532bec841488f8cde416416e488d911a02940518928911b2234053888e8883028c06c8440a2f718e4358861f26f545960bb8fdaa2b310cc2fe9131285a4bfc9db5127a26247d40c7815b1d094356396929b18d619c418b81c3085a1d5cadd50c38bb61c44a4650bf9812417612d80149c3b00b4ac44a1982ea05cc50c4d6d9bfe35b470e4c0d87fe070c21583a5062e522c1a793d927ae30248a58c0ca00f0bc44914f3b87362d4a798c2f313f507e621981f919153c8621981c30eae09549e282fd01da1edc645917b05b1229e4538d2d1189382ead78c2495bb0bdc56045dd84b61772460c5e30eaa10044604a83950648a456e4dab87ce0f9453a4da5885e22f24a1c3170856070c948825707fe4f644a14d71886e313a460c705118255da662c705074a5232647c71d170530368eb8c0c877f0e7c6d5427787ca0bcc0fa8277065b0efc19648c1a46e0e94346905d274d228e4608d2d114531f68358168982722046728b8297df1e1458b49a58b02303a4a1c3a50e0a4f5ca45914b28d648e2497c5811187006c60748bd81da51a46df48338bce304a132c4150f2a0fac9ea917104ca4e2a3cac7ef198a517a32bd2b307be382a0c9c7330852070420083a5062e489c9fb871f03264c1c0ad8015069e096c60444e988261bd2125c3e70de9006e00d8bec8153250c44a931b125d006e4c0801b1186317a00dc01b04961dec3c088c3015235c48fa80d92652245c05282f717de1e52054c0e1150a23e405280a9176d006e4618c5f1836006c46185bf0bd2181441c87f91e6213a41f38657108e0e5447744e99e62006c2df85e90c0a20e43fc88c309d221f40708a7a822f0f9c1f288bc8037230c62f824b003626947908bb90496230c00d89a518fa323c35088330f52045a647cf2111f131f679080e11509269646180e10bfe034c63e89a5014a4ef24d2cc7d11860384069801b0bfe1e146d289a498fb006c461881f8f0a23f2165c81f059631f200dc8c30496006c2ff8c8f0a5a51fc0328df6991f038435b85ff218a323a798d3290495230e12585fb10b2006a125c24b1301206617b83e71cf9193e28a92088497193c12580e10bfe230c40c85150ef614b435b8f3115c327ec34f8a529187092c0708819118616fc2f585150c0a20e43fc8aad1b522ed2461c7810c9d20661258c5f0c9e092c07085ff0ef614b4570464f8496193c40c8515116d20663278a550496038445b85bf0bd2181441987a91031193e1258c5f0496230c07089250b7e17ac3278604918717ac2df860510661ea412580e11186045c5564d7181c22ab2671c785155d230e2df85eb0c0a092c0708ce31186108441c87f911fa571ca2f4ce38bfe092c29680e10f0a2b8635b90c51e61193e28a88330f52045c55845dd8852435220cc2551ae1092e1258a3c861f039c07580148497338c12585eb061e2e0c85684191fce1fbc5da8d971622057c5a9430f99c607042df801b0852401c20985871e76301c55690bf0a6a057c2ee870307ce1d542048ae116a64e1c1cd8d9703ea193c99b87f126ce1f74187832ca17f30646038aad02be1a7c7f98b529e7707049598f3b180d419e179945ea00f092c5da4f3b880a095405f82fd02ba35c495c900e99c7338c51e4e0b874a382a671c24b176a27744b0c3e91fb2258499f87af035e338a585cb0b138d092e00d842505fe092c1fe8cbd25561e141d78f3b200e28f279dc2ff1e75401e2f58b83215a401c3de4f3b84aa1662125c24b00360bfc79d878514a53cee3c08f3b1f1b1e146184f3b93ba1e142f584251f1a3f9ca6b90ad07aa3cec5ca4f8d8b7e1ebc6c48d2d16be459c55f4f298f0a277a125c01b13ba0bfc51e83f70f4e1e0421285eb1e522b0479994d704960f545408f3b87524a02799c3f70b7e4592794c7812966306a782d2db0f3d0ade20b820d056d1f5e46f80148f6b145446c47658d3e30c213dc3f50d3e1d4469680a70f5e1ed43b287e50fae09ea6ddc16f2b41206608b89fa8b330ff405f95251ae10bae20f87532a4103d63c289d480372fb400d8c5f160e03d4175878118350bae175824d1e5203d44c08c190f4e0fd4415869f13ba21cc43d87d70b0e301c8ce95b31e0a4bca175c01b0a2a0bac274c0e111850bae58380f50f02306c00d850f1e5203d46dd8981155a306418084e9084e17ec5e5942d03da03940c882eb265513a651e84e91032))) (q (ReplayFast.packedGroup 6 0x7445a94a81a1ee47a2537cd4f225238da4d8cf2d23f24a6a4d7c781176926ae71b8d4f25c6544a4bac579180d25266998c0e926715e45d741d192920744699893283a307445da4969a25a1cea4a2c975105625124a4c94903a226ac4b489ab1382057c5d449ab93020fe449789dd12aa26924d1d0d9139125f600d89558bc23c540eb49538b6a4dba4a8c7851769253e9948bb0929325244a6c92f130125264c089490b0e160460385df0806070c9b48c0e929326042c385810b16303c60389439832200c5e947358a2e4c6a232c46508c61cd20e8c1d116a5233e4d18a6f02a615e4536489b9aba053c0a185a11a191f4e07487b581ca41320e8c7b503a21f4c467889b125e254a467c62f00351f4e3da81d10fa618bc44dc159160215e458147d383a21ed43e9829713611f4e3da81d111361f4c467877b128614844a6894912a125362c0894c8fa7233c38587d3181a0e9418b90c31ae125362c58af2919f233c2c085871619250e4a1895512a21e444a4c57f1291250e2c0858b162e1e4457948cf929e15e44a8489b8f6a4ca43e9cfd90f621fc44a6897d15a51ed60e887d30ef617f421987b523ea50b49de47b58f6a006c44d892f107a24c4497801b0822262c46789768f6b1ed44d78fdd13b924d620892148f6b1ed400d889b125e250c498489ba24e45623dac297113631fc5408ef51356208c3f887f710ea1fb461c85c11f061814287887119461ed449a4ef5927216044f64c7f913631d44ee4a8185d226a244dc89b15023bd463f4f838bce303a77ac411086e2b146518cd38a421e42651c5811907162c5f04c7f882210dc63f8ac5958a485263fc58124c52a06208921505d22afa44dc5fd0eae070c44d872b066a31fc60389810822464c90a839505d22a0263fd07521b242d48ab916092ff179c4bf47d383a235c43e989af256a2772564c9db0af227624d7c41112e70bb490a47d38fa618bc499c15911a7301c460c579181d1f4e3e988d311824c244f048c1882224b455847d392661c144b9892f003624dc460938720561a5c04e8947261a262c5c194290fa525ce98489dc928707242088437125e3e0c56281f712ed24ce2088aad125b0ba490a48d3925e2642467c5e705da0fa42e181f71af2139485348cd84ae4052422c581130120f649789828f6b17042bc857f126621c4496462f82aa18ba392c3e7134d188e2f48ab0857344c40be91f5191a17f43ab81c30bc2054c64182b7812e16e42a086210c461c9441e41d1856e0ae40e88bf1108a25cc46681512476250c3bd959511a6454446788dd0f6a18424b9c2b70572074442288e102a2250c3bd897307d222a24b9cbf111de24944adcce511161fe48eb484583a22fc415c82b7108a2b240a8923b12861dec9a189af2b162b643088b1c908b2d4c2088bf102a248ec4a1877b108a27c44e9853b170616fc308484592b621145ff495b87d22114226945d16f107460e888d903a20adc47081511152104421b82e72429184638e8cb083a30ae415b81d1159205444d98a610b8635d420a877b1639074615b8b5303a205444ee41d18b860744556435d882a170443285790a2a0d7215cc2b9056e2b2446c861110be05445f88b1b13662b6420782f907d617042f393f3214e32540808aff0afe15e428786e50d2e2bdc8f88b0e90bf0ffc1d881c308560c5c65193d727b2452a308c8d9163629842e08151136635d420a840f163a334c56c42b985722fc430888e108220bc45af85c121523254080850f0a2e145437286970af22d1c5a591f116b1184615c82b702a2184449188a91ae2435447783eb19d21fc48eb435d87d6179c21f8c9502020d743f7461185e20adc15c815117e2104460c85c12152325408086110a1e145c29d86e50d2e15e44e591f113c90d76440835c8c231044178921486bb18c471d87730e2e184215cc91716a60adc0a889ab089a1fc43d88aad264a277215bc981056e2d4c60c8403125e26942ef81c30bf63bd458842b7856e0fac2e082b912b622744a9889b27de49cc2088c0f21521fc42878d830a2e21d44bb89730af221c44c342b9856e0ae463f8aca85730ae463f88e28573104417892731f3604043f788810fb2160442f8c0f17e2226c1ae85fb14e22d8406c842d0d7a0ae263fc89b13490ade4c08b830b02303c94083350d7a2c1c63f87ef0fb216045f882b715594cce2c38ab4a50310dc89fc75d189d217e31885e90ee631542c386c10d7e217a6a2c4131a890cbe9e5928084d30c441f687f104d21f7419748bd884e369c95f83c7117939ae0a380bc9b8f371c11582451cd509a63a887ef0fe21f9443a8268866735dc3778332a04f44fc30c9026a10b0eeca714e8784663a1a7a7c17f2991387e22c90af09ae141c3208d869aff141c84284631afd383670f8e0d1ed608cc7a74fc783ea3b72728c00d0012069a70fce51044e08fc70f4e519f1e08947284e419c824ccc7e34e41894212b42578e409c9b393424e8e46a7ff00d423553f7a30a140a9f3c05d033d4e3e005938ea7c301dc03880148ef30fac1cd8778a7bb04e48695083aa82420a12cc2590b714f5602d81ba902f0c0440b462fa6420514742425d84ba18ba2e4c5c907e632029dec0e51e091bce3798d8ca75f143c0965393a64e017426552cf87564b3a9c4d3a705c54da62fd8ef48e23) (q (ReplayFast.packedGroup 6 0x19040d1825d8afe303a0d1cbd10b0225c20cac0a9064a441c65a8325220e00cc38580a9032a065c0d180ed085e17fc31d842d111a190494a937b04ba1e22320c5d908b25694ad885a70b62400231dc78922b2520a0cac16103290ebe4948afb15de252a18cc5e9106506560768317029a065431d8014832f05840cb41a3875e33ea054c0a90346006c497889512f2303c2f38944834700cc0af8319061a00cc1929107029a05849d291f5064a441c01985ff075e05844bf870b01520fe40a693a50e1a10bca268e5f0b524bfc0d180cd00b65394a2c83d50c810c6618c8af0987f05349d24af1864a441c01985ff02c202a40a6911d0f1125fe21781c30bf643640a68473274a458483a470d87f210bc0e18317032a0d3ca4590be86330c9488383af15e102a63c2830d0066057c2ff8319003624bc44a852d12fe02a218cc0332906100c3aa8325220e10bc0e18319029a0f8412d94550e9a058472f801525f2016c85e431988061c34a41842f0632412485b465d8bb6070c9b441f9a0b60b8a054c92f015107c621782d90ce2070c3aa840307c204fc0fc81f10d92167432e95768d5309543544bcb8f8a46224d5c46f099500ce019894c8ff7167c966472f8482091478646a9885e51a40f4419781da10bca2881970322404c31dc0bd225910b61ea83c7059718ec9c1403383860c9488385ff00664acc18b83a5032a4dcc165935f0f1217f48fa8c6b05aa10b2165c3a5062e10bc0e183f90e3e4c1ca45834f01ae000416581e880670c9488380330eae17f43c08cb523ea44c43fd86a90e5e1d348eb830d1ead1cbe0198325220e1d5c65a91310bfa1fec35491f50f0210bc8eb830d135630fca0286c522de3d7c7bf921b213250cc9bc46a9885e070c0708cae80670c9488380331b7e0a5c6c7937901ad00ce19291070bfe1aa419d830d075e00ca19dd23b05f61e22019c325220e51fc19d8741064a441c21786a90066303c397896783d2442c300472fa6f2486c64386ad80b63d7a019c325220e0c349ed8bcb058200cc7af433b864a441c21786a90676526c35681e91cbe0b0401486468d5b0c34a8a804f1796544c160864686770c94883842f0d520cec35681e886771aa43978325220e10bc186878507f2259c19d945907aa0c649bc813f274a190681482e286770c94883842f0f0a0fe40e186410e3e0cec88949678d520c94883872f26f231a464380f112cd321e9b980d698d317fc2978cd72ab9259e1929107085e3fac2d4859d25fe4de44b3845b0a1603349b9805b282d259e9bc820522251cbe1929107061a2f2c356c2c1282d1aa61929107085e17fc35683af0e921d343c490090bbe55dc35481e90e5e23d6013850c8e5f259c6438db48d53177cabb86a90d4640244308325220e23d407883af12ce40348c68c69227a50cc3978624a01b41646da49678bfe4e542978cd70a063bf4806896691eb0c94883842f0bfe3fac2fd95151b064e542978cd7227a016c94646ad864a441c21785ff21b61e2420185df247655dc96886a30d520f5418d86250d5a19ac33282da8d5b17fc192910721b61e2421785df2aee48ec20192d10d5242dc18c93a5004e0f54351831b0c4a1f142ff8325220e436c01691f10a5e335c28193531e161ab447a51f18bfe0c9488390db0f12177c9ca9576a2b31c1420192d10e9e0f5418d90df0e7619d4171488d8cfe4a5433582e28153034c054888d1cc5417682e94669fa73bf411c8f2e90db0fcc4364d83a32a456416e49458c0a20c443a8945107922566c18fd3112907e61ea831703f147a609984fd02552bc61fc842f0895119629a81c30bb22bc426b8464a3af0b549f89360a2c31364809515985b2408480f866f0c05454617e825507fe07f24d8c05d136144b612d9014a24f187430c873aa20f441c4c049398b82170c49c468d8d1a1aca883c5811cfd2e3661493e31719210e20882e92452210c9e6498782be261a823c5e3198939fe6078823904639fc8238b07220e1e140ac83ad02a2107460389dd183217ac2c28db717a5441e0e88b07208e39fc0a8910701c2277420e85eb102207843de8ac50f6224649928abea20f1e144114e7f9046411c8938e7ea15b077c856816f220e2e52893cb0700364bc4854801b1eea260420e85eb0b16449c0ef90ad21b205bc8838b6ca24f162c3de8b1119d2268a854c785183139fe58381d1003617fc07c90a91eea436466b852f224e39fc06e9594a24f1e5c48b50f780ea4a42861cd210375411e0e88a3c9c0b411c7024ac587ee4ff24c5c5c30b7a2672411c823181d25ce497898a90472c1c4118bb5158a10444b989dc958b054400d482383a22c1c5da8a3d21862b1487b82ed082210fc41183e913dd43de4ee86b518312b16a1984030e0a48ec01e86a90d46189485089dd12c22b141d881590e9e301c33f90d58b0a2f4a562c4111589430e0a890a982be3dd2408c811122d3fde862945a948b17042de8a449fb318ec3a74f2d81860a7a4b6c92f12d93c562e18ff6815702ac4044ef5944e0ba44fd4dc199ae3bf26ddc3e720050b4603d82d09b6f01ec6dd81ba9adb1e145844d0d872636da66cccd91acd328e0d795a090bb05e442e4c7f94e22d2c4158b5e962f35b46e0814b03d2503c0964af38386053c20281430f9250b49ef8f7b07c24a6c8bc926c83a3) (ReplayFast.packedGroup 6 0x65c0ac803d160e10741d88e7f0bce1aa41d08db717bd1aa63068c248a8b24742a289e48c770c9401e8e7f0af215fc2cd860d032e0ec45838159083a179c0cb863b171a15145ed8db7123918360cb8151032e18340ac8f148c1b0c9401e8e7f032e15e430686a382b22792306c325007a39fc58387850b3615e40cb81592af21ec43f892291779166e192803d1cfe15e40cb815915691516391923e885b17040b6403d832e056401e4403a0e628d201ec19702a200f20fcd3e3170504fe2e085bd156d00f601e859b085a1dec01e89a7032e10b4201803d0f0a2a145608a7b0c1a1fbc1c990c0807b07e409f899f03f204fc21681970ef6100c2a285c9007a1a6e5218579149100f60818197076200f451a8f312a4d00f601e8a2e8b9316145214545827e10b40fc8785144904fe4ee813f0a8a10b40cb84030b922e2c34d8c2688070ec4201875503f9172620983e70b920bcc21f469b8b8618343d795788c1b170c66c413f92a210b201ed4330e0a100c09f803d0d4642842eed0990e9d15163bd842d8a8a10b42cdc1f913f110b62cd8d710859166e2a289a70bba15142168aa9032e2b142bc8fd702de166c55d442d8a8a10b40cb88c725de2a122eecaaf0a8b07e42a2899b0a8a07e451f854503f2290c0fc842d0a8a17742bc88b31492065c97781f90c1a1ad451281031e62517a2eeca39032e0ec42bc8585147617745164545832e151434d842d0bfe229497787888a8b151434dc69b18321ad45da841320cd1a6e216819725de245a2cdc3b10e5621ac2ee85730d8e46140dd442d885a2ab22a2cac9032e0ec42ee8d7a885b277421686a90f0210b4aa18c190bd64c6c98987af26fe47b4318869b0ea222047f385150bd606fc60d8c071a264e4497e86e70a8a196406d84d50b351aa68648bb48c83040c21f460d8e661e722eed4330e5621ac9e0928e885b07e451e417982f2281a1fcd041043a19ac2674161a082058410e41fd862e50fc0fe8f0487ab0154a3b42bd8bd641da0fec1c70bb907e60cb82bd076236fc0c188590b3a369c65a842f263e03b40fe87052aee52341ea9159111a08740fc41fd857a32d40fe43ad9b7e060c0be88590b52369c076842f00ea46e4306905c857b065c15e80f181e247d21a5c30d28cd0af60cb8151057a07f60fe8c4e86770d2c8d742c19fd6096c87942bd832e1d5420182bd062e0e8ca1f923704b63c1215ec1fd032e0cec1d68c5f181e065c0ac85790bce274430288310f620af416043ad83fa100c382803d027e065c1d8842f28aa0c3485b80f181de03c478243578e9e449c23742c1914e243215ec5e713a218144178831107222043d887f9057a339443e82c0867717ec0c3814502aa203a160cb0b17590af65bb89bf27d62d92143c8a311ed07f62178197075a405c64f8781032e054421783f90386065c9778d3303fa4d443c283ad02b2550c60d8287032e05646998c0f0af22df2143cc0f0e3a106c65880190a1e335c3a0873b0cea46a46a6864683fb10bc80b825b057a07a40c18f04832f2604019c033064a441c49781fd032e16045f841978eae10c49e283ff05fa030c0cb9283050d065e1ff825505fa030c0f8915105421e7c0cb801483fb24bc019923b064a441c8b38c4e806707f4019892f118620f44bb89470f4e15e44c389368497135c84c4033930200cc0af8b10806707f40198325220e10b41258939127e251c49b898f12de0fd420987951fce3f5c0b782c1132232244b291830e56006435a8357267d0b06209879504ca1aa44b2424b885a092c160833b0b0227aa19dc9610c810b0601982c1049710b40fe8325220e1bd42f5870d067626a44e183f504961ccc913816f073e281a19dc9610b0e2ef4385947106751c364f7896117891bd60198a3c8d5310a418b8d94885b26044d28781085a161c613870b28e240ca216c03303fa10b421086a90dea162c4d18c388deb00cc21683a10dea1c2ca388ce90f7a469c2c58b708deb161c5c591a719d21ef2354c5eb13de2afc85687bd0f6221b2216c58714861c2ca38858b145d07f601981fd003624bc354877b208e25cc5c1842d127d1aa60fe892f00661e1449f897712de251c49b8413259110b69f1899083fb26042ef8cc50f0a07f40af842d0bd62ea42098b830dea0f9c999442d8066057c3b641fd8bbe33143c281fd085a092c320c581176118ee4f493e3137d10b60fe85df198a1e141258ba90e220cee2c58ba0849717ac4b084131706092c4d441fd806607f4160c581149107f6019858b0eda1c4451741f184b6039c26c80b10135068e29090ae832f03ac85b4195a082501c0b0c6750ae504fe30c861b260102a6865951a806717fc1929107085e00cc05481c302c2006c497819505fa225409f80f1058214b40cb8bf119fe32bc3a18e990aba00620cbd16f26b504fe0548325220e095409f842f03863fac2d5915a827f02a41929107006605840ca82fd125e225400d81c3256610bc2ff81e91fd614b4a8a85ab1ffa04fc9ad4195803617fc0ca80ed1e42364c0e192b304aa459c0f88788832b070c959819701e203bc9db83ff04aa55ac0fe8194832f070c95986a882c30c9488380a9006605840cb8c3f0bfe47d419d4197864a441c054803303864acc0b08195987e1aa2054c94d064a441c21780330e1602a40cb8195074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a12373c0a502a603b420b82a703a20c4437a8ce5110a1d4ca7a81bd07da1b9c79489c28deb2ac405280ed0dea0a9c0e887051f1a2f1a382c1bd054e10dc1748ceb1ee11bd60a989e081db306c672888b0ff203b4374835f1ada2b8a1afc0ed0622339444387e30e3a106c6df816f071e0d7a076cce5110a1ec40fd803d03a203b453589b71a5a2d2a1d6c3ab07591b1e17f88bc83f702940fd869b181d07ee0fd80a50d8e2e0a0fdc0a51b8607ec0e88c1b0dea27740de8ce5110a0bac55646f5814a07ec58346c7a64637fc3da469b8fa64c8229ccabd1a662a32169cbb505a615fc54c42d387ca0ba4363857f17ad0ae61f286c683f736fc0f881832099029616980a5191a14e46d181fb05724ee460785e70f02317c612869b24122ad234dc90d153e2ddc5d382f71951198e1c68f028a730b4c052913102fa14e48fa42b9814a323446041fb9b86045415c40a5980e07ec052869b0dea198c2bc8c0f05a64c8498f83c326ae167c9948d33216607442f48b3d0e2a1dc44428889111621d43f687f91aee00f448c8bb714e61a842268af88cc70b4c0fd869b0cc64c8446046f595fa230208ac14f245605f48d991b8814b07ec169869b014a2304699932115fa2eb44808a8f15da198c9828bc8814b1a6c0fd82d3007a36ac2bc8c0f26424c7c57e932901b2198c20681d10dea298c21f87f10fea21d43d4881d022a35dc56180a518011bd621b892711ba50dca8788f28d3707ec16985e111824c840c3931f15fa53a41e181d704f3031ca8480590e7107ee1698f3d0d362aa460182d30d3607ec07681d11b860fb413c8c0b0e0a1bd443947058e0a20ac6124705aa5e3a845fb427984f21a6c3c28bae8d370b4c79e88c08c771e145d84539829e3a1213cc2d30a722aa40fd80ed03a2370c79e827917122c345f9838d0c763c0c610427983f603b40e88dc30d3609e45be82e907ca0e343638c291e062fe213cc0ed03f60744815809d04f22df234dc3e516262b5417986c68a730b4c79e8539155603b452e81fb14f603b40e883e512b62ac229cc2d303f603b40e88f3d0af214e431d8b7f05d2543c608463b81da07ec0e88f3d2056027413c8b7e8a7303b479e8b0284f3093417483e5071a4bac6c592410fe21b943ea8279270d0c769208ad283f703b43e48dff08560eac2ce911b078a0c746f640ed90b236fc076859d0b52060c0be824703f50b4e29c863b0e0a18ec29c82d3277224744f28ab50b8635d42078b8a8c77230429c91f5007a34cc219877b0e560cd42058b3d059e4ee4816460d807a29c229ccc070a7215e46078d33176914e64ee85bd05a614e430683991acd183601e86a3244629aa29cc03d0a7218343d887f11b662ac2306c03d16ad14e6a5388e519be29d2299c411082a26d218cc7f91b650b4e16983190a6610dc382453385a60c646468c030a660c641698baf196a07448988c8d136205bc9dc8b01037a2e2c55a82e91ee21fcc2ac8cf88a67276418cc2d3196a0744646831929a215e42998cb503a2529c3d887f1277232342bc860d17610c661698c8d0af2276a169c3190c760b4c1d383ad88561a6a169c63b075a0c64169870d175e06f4580932301b22aa43a992290fde1fc43ec83ab0a711c4601a85048e1b0b4c605463b85a60c641d6863b175e074460586b5071a2df235ac5c31acd166e6728fdf0dd10eb616989d886330b4c01e8afd075a36fc0768da7063205bc0c1817d0d6a170c2cd82ff169e04cc095850f013a181481e92328b370c6401e859b169e1c445c48bf315662eec5c9870c8e232ebc2e1803d0e221c8c302850f24d204b2391c82f106222043d88ce52ac629f40538b768e232ae45c78bf9081e1c361c68d268b37170c18c80bd025a04ac28782e50c0a20bc41c88810ff2166c1f495730e1a2d6a2cdcbc10b362d92386c6e9067e2e3a35ac9b913d226fc4f18311071e43b2299c78518550b4e16989dd0c760744a5387b10fe21ebc44083ef0a662ed498f840d030e4c8499481d10dd210f4541838b0bd24b9c38a8737037601d4742453383a2529c3d885790fe20fbc5da8b190a6518363748ad7245229fa169c5bd15fa0eb4076831913ba0b4c2bc82ff0d6a04cca53850f26310b4e4ee8dbf02fa060c57e8da701da0eb430682d30af21aa4a5387b10fe21ba45bf460d863216f401e80bd269604b4095850f05ca181430688312af61ec420a840f294e2cb2382c781175d1bd64408ce516f91b9e17486c7871a20ea35acd330d5300f45a842d38af22ee435a894f007a1aa45d28a8521661d4c5b182d315c51ad657e8bb08d53074457e8b368d4700f4470463b8c76301a34dc1850376446c03a831d1cd118ee69988c08c1b16145cf459b99ca2ec22a2ce512b0a418406a452999ca23aa1d0c3f50eba100c51a887b0d3e49fc8a3403d87420c9401e8e7f03a2065c0ac842d8aaa1a6a1d0c19702a218340cb83a102b2550a1d0c325007a065c73f859b074215e421686a287431e042cd860d064a00f4583841d1cfe179c1d0857f0af210b44ef83f513820ba4ae188430a5235e464a850f13d2273443189d6885b0c9401e8e7f0af22c1c3068be30a8a10b40cb8159175d151601e8b07083a24b43068bb6885b48a4802842c8743166c192803d1cfe18ec2bf8579064a065c0ac803d160e39fc2a289e5064a) (ReplayFast.packedGroup 6 0x17242e0863b01b20c3c0f08fe70fde48a458345c9882617ac2e48daf0c7603640f08fe70fde48a458d463ba02a18ec00a850f00de429c172812a8b9307c418780150c7601bc287812b05ca36bcae1421b8e9a3b6a0fdc0910582054c9848a450286053c06085c903f628fc01e8a39141e1bbc10d8c948b930244187934b0b9228b235ac30505a11a3650b92ab148d18ee80a92910259188e210841d15d914eea688bb68a7304e40b545378b7e3302051c515014514b641893b10c09111e302851115250b061608bb4888733a460c44278ef63062160c1e713ba0b04556441b87d2106a10cc21917fd106e503855d0de50e9e2e185bf13310d7e04889f8862b3f9c44083139a3e5212170c399194105e61c6817882f7220402081bf0ea61dcc3b8865905c21f940bd9171062a1eb2170c24f04a21e920bdc1bf0ea645c43f2831302f50b4e1cc933e8583104c1799214850f1dec58d4277873209da10dc411140107ee77a8a0483cf024451e41e5812200f450940ed813a48ca052c16b038a441204ac3ab2a3e10a47a78014812302543c080a502a603b40488c5f03ca024407680d303ce02542ff852d0d6e0c241738fad1cde43148fa80d913ba41942218aa2812302543c080a502a607ec04a8091007a079420580ed226210cc3ab81c32a2240fa0fdc09103ca00f4205809508661d5c05291310386060ca8883e104b64132048c1e501da0254052803d0bfe079c94d840b08661d5c0e1902722f202440fd8c8b29d24ee419141fb830a5282048c3e112a60244a7241e7812a02940ab959c83cb1dec04a40f58bb216e426c904c812b02544a480a5012a303c2fd81872242054c0f380f503ca07ec10d8515278e14ec9118a9c8437275438a873313fe32c420d8b6283f7079c052809501da303c0a981e513aa00f44e285fb030e448438a80f50bd24c7c20689190ee2221443a90f10ec50796052809501da303c29a81870bf6079c01e85ff0bb61c0c2968c5f0aa6055c0a38d3724a23b640e8830905ce3ebc642832b1f2d03d604a894901da079c052881d02a6079431180f51359079607681e7012a303c0c380a5103a054c06985fb03ca17fc2968157028e203c18482e713ba028473741e7814a025460785d9038617ec0c385350ade448466e875b09ae15820f2c0ed123503d62e1803d11962a9c53a80a38f46181204ac0a502a602540768c5f0bfe14b406985e703ca03d43c289dd03ce4c6c7318605014620c46748aa483cf03b404a8c5f0bfe14b40f287850d6e034c86293851ce5079604a80ed18be17fc29680d30bce27740f2931b20a6398a0f2c9dd0b8602540768c5f0bfe14b42f381e7170618140c288311d321ec42ae828713fe246a04ac0a502a6079404a87c90b52169c1d381fb2645025604a8b8283f7061405285d901da17fc3c2815703760d2c881804d29ca4cdc359861f03f5079604a81e51705085e00c867323110796215818501da02942ff815706960b9c18491b103c907ee183821b22b9079e0e98c1b0b362ed20e9c03d16a502561a880ed014a00f404a83b302ae07ec0e982e1060e085c3a38d4e83a727740fd81d101da025421380a50b86074c0f685a72b4a116466b81e683a707ec0e880ed012a109c9d680a502ae1e144ee85c30aaa060c8dc82d3257e0f2c0e9845903664c9c28781e7858236220e9c3ef0b8617640e185ff19ae0b040e981e7011e478a169c0ed03f60c1a0e9cfeb0b4e569423181d3013a18ea160c5c30bce4c620fdc0a5012a055c2138351007a0d2c0c1817d23724e9412d912d1fd602742d385ab03f60b04223905c83f7109c05289dd0b860d442f380ed038600f4ad2845919ae07ec95f83e32632074a0fdc4470d19025605285ff236217fc3c480a501da07ec173830906be1164ad889dd03a20fbc0ab85c30bb2179c04a81e5078610340e782d322061414287931902d90d7e2ff852f1b810b4e18482e703a207ac2d395a508b213dc280921505a642c446841e58aaa17fc9d681ed03d2169c88195a529ca116427b8cd70d123af42ad8fa4812b03b44ee81fb05ce0c240e880a502ae0d442aa803d0bfe46e435a84d90b4e14dc04a83c3079e10340f281cf01360d7c28081b3242a14e466b82d3165e2b7a04ac4d90eaa070c7f593bb01291ad62ff81b52b4a34dc22c852f19ae3ebca638f968d533b342ad8fcc8d1b0f849da93f88c77539434690148a73116438195a50b4e56c43aa81c3030646e4993835f2206079404ac0950ed653921afcfeb07860f3c0e784fd20290b0621781c302fa46e49d286db058107ee052815703f60d2e0a38e5e83f702940ab842f01da0d440c1817d23724e9412d834a81db03b48fa80e5014a10cc2fe942d209903b629c80a50d36303c076835f03a2306c672888510ea106c1888acd01da1d440e883f1014a054c0fd88750c7606f41e08aff049a2a7231dc9d3105626a21afc35f0c761b1c5dc463b886e44fc076c0ed0a732e0c1d6cda7075903b605280ed183618ec35485390f0a1a6c54446a98dea1ad435446f5814a054c4d3463b81da306c2f486a90836029437a81bd0d6a1c1438682eb110a1dc438a94a30c7630aa386c69b17de2b9a382cd8f0d8e2ec235ac38d0d691bd605286e782a62772354c1d11b1e1aa2076c0ed054e074437a8ce511161fe437386e919c6)) (q (ReplayFast.packedGroup 6 0x387c265805d0179045e5e9817b022e079c0b685eb0e6a170c674883121ca18120bdc1e70bd605b439a80db0f0a045c491416d80da054c4e5803d00da054c4dd81170bfe22a428b81f5250a52aa08bc0ad007a079c08b82eb02da2d1c0fa80db07664a14769838f17ca2f9c5b88ce904ea22143de831317c105b617581e707e6170c06d80ff0bd606fc0d4803d07664a145a981f519c23b4c1c7857f063210840ee832d0e8e3b84193816d03661ebc7478fe70fca4e44126817a865b473c76d8ed9048604a47684319972e09d461642eb8dce01b2160cd3f1fde0052157d01f05b5079628a931883a721d418c406d955a301c0f385eb01b6074c08b90d500da0ecc15782c10c9e15e4607814303ca2fb2160c0db076600f435185791226050c0f286b7218a4a147e342af822e30620f2c14f206e02d498541d3822e074c82889dc815b1e0406d409186464d9a036cc0700da036c1d98091029e050c03d83fd25f600f42bc8c0f26164b3c05690350b3e167470292851ebd0246036811701b60ff41d992fb0f024bc4048803d21aa30945ac8c2714862f6c5fa8b0f0ea20fd421081bf0afe20ac1268c1f10fe1fac1888b83031a0aba0eec5eb037605bcacf886c80db01b40ee82c101b600f41d98275171607d41c78ed3290244a493e941680db16f40f281dd0582036c1d9878104ea045c19692f302de01b45c1849513dd01b617594d100d90cb62c28bd513910bae2f5959f294d07960488a390122045c160898b03ba09d45298495143d077637982c107da036c048803d022e079456494d12a86077460f857f179d0796aa18bdd05d6077603d85eb076607940dd816f02fe05ac016816d0f5e1ec47f3883103ba181406c93ae85d7279c2bc89ec8583036c048803d141e0b042f583b30f0226dc5b08b59084216146db8b46858300f408b8b5480af015c1fc4275a59e451469e807b20b109ae1d981ba83f70ecc97d41e5876601eca9481bb0272069a08bc78501b5040634f8bc481b72ed40f281fb04d600f40808a7301b62a7430685eb05d616fc08b410184ea16fc13581fb0bd6079408081178c0a1454463410190721fe421e83e504d607ec0f2877b0202045c465427583ca036c551426b8582079401e827504d60d7c21e832d00f6054c967844714fa18ec37444478b7e2afc377879b17050cb621e835f0b7e09ac13a82c103f607940a9832d15362a54377879b273e29da196c5bf007a29cc2f58511065910f601e81e514d50d7e13582750582079406d803d14d22a942e0835f00f6054c54f86ef0f364b3c53c435f81b60794160815306bd09ae16081e502a62aec01e827514e607ec2f581e50c1a05e4135807b088e0eac0dd816f0732281a135c2c103ca09ac54b858502a62aca135c2c103ca07ec13a826b02a600f42f585bf087a144430285c91061111e2bc8a7c887b15e454a4275858207ec2f581e501b6054c8158745015a01bc13a818b03760e2c391835f0b7e10f41f2933f0fee1fb4223443d807a29b42c28a6686bf2a7c2c28a9084eb0b040fd85eb03ca09d41f2835f02f22aea1afc2c103ca40ac3a2806f1dc629ea196c60505d720e43fc82d284eb072401e88ce84d70b040a981e501b62a7c2bc8aa083f70d7c0f2c1e504d61c3440c891683cb1c3404881e503f609ac0489533058207941cc877b2056027413a83ab28f909d608183e72a6607d41cc843b0fe21f543ee832d04e909ae38682c104d60bac20985eb183220ac34f8db1241221cc85282e50a1e3f9c1c58fd703c205bc06c81bb026201bc3a242eb84d61c34048803d141e07ee51f81fb105509ae160870d0e0a09ac2df83e7082617ac815874500de4cb4056836b01fe15540d4803d0ef606ec1c583ab0e46281c99f87ef0fe21fdc3f686050a222d047f381e1037e2f9c5c182eb02f509ae160902b0e8a01bc38280ad02a61c34048803d265a0dac2df83e70ef606ec1c583ab02061c8c21e87f10fee1f743f687370e7614442c2826b0c091cee50d831126051cde508858514151c8e0a1932d27411c3606d8bec8e0b0b0437ac15311a51bce0488a3b012210b2363c57911691ad62bc8bf481b7036c5da4117882600f408b882f10724e743fc88bf108e10fc1c582e5101653fc45d40db81b62ab231dc7f10b9321d4557831994d635dc5544101882603d617c843e81b7079c20982c1007a036c07a8da905ee1fbc3f88fe710ea0c6460c8cad0202143c28b869702a63f5c0b785e112ea303c2fc872b0ae24c5429e8509018e4f945a08d77179d04fe60586ef16ad03d616081c106321d5c2e485f90e5604fc29a90b501e904fe0f38413027e036c48c813f007a238c48e86ef2b8e3e6a2e4c2c1027e303c2bc815312210c6662780db83ce0b0401e877b0632054c4ba8c0f180e17ac2098da90fde3f9c0f080db01b23f5c020816f11020f9c80182f70b7a1614ae18bd30a1e2c1c5a98c1b0ebe315438a9315194e02545c1917104a2001a18cc13f122d07ee18c887e827f0b040a9813f01822ebc0fd85850d6a2e6a0fdc13f0582054c5d78143029e0304187934b0b0a2e6a09fc2c113ea0f1c1f18143029e4c2406081530bc202440fd85eb0826172409f863b01b20c3c0f0835b1fce143c3f7843f05ca0b4409a806f25b203f22e4c9f5078e0f8c0a1814f261203040a984130bd6) (q (ReplayFast.packedGroup 6 0x303c43585850bb214d489294a91ab5161624a8bf10e1a161c375899c85a726bc3c0842d05a6170c4b0858129e22fc445642d3885a26bc070849517e21dec454899f0b0a17ac16986ea892b32cc4cf442d930207842e180ad0f0202943bd8bf10bce30641afc35f245d109e3d88d8886bf4adc0b6c16d19ad07864ee80e181c2109c2c381e11bfa301a0f0c9af084e07843ae80e103920304192842d0e0a12542c8835f0de6320a2c8c5c1039203041f28a031b2e1fc42c588750ec21b946c38bd0892b1604213442d884e161c4d7842d147207842138587135e03840e485e10182300c395839b0b820f942f58413267e281c7f987f702de1a5c3f69315243e1812216ccb308590d7e060840502ba0d7c95c919a884f091c07041e181c207244d7842703c21dec6fe87050b21078621381e10d99109e0708117130607860f080e181c217f44d781c10eae109c35183130736161c603858109291a8e07086a313011256607907509b21192213c0e11b463062070c49501c2109c51e449b85ee27ea213c0ad135e17ac4c082d387ca0e6c6598a072266303a070c495135e03847ee8c0f0626179c21382d302a624fa169cc5f0b82181441c87f907ca0b4a24ac8d301c226bc3bd870d0dd6126c24a46eb8e461bac6bb8c068e4702b448e8c7b11391c3605686cd13051c1639585f903821d5c83a84d9216a413a379c5211c3d1b9e1e390148d4710cc2fe83250eae02b49228af28c9f3f74056463b8af223ea311c91d05ee2ad2306c89d05ee251a0d1c1a309b218322dec5bd180d187600d80e1015906660cc8b008c1b11640a593e126e2413a2c8ca3f19663042232c1c30bf21d5c83a84652b621b9464e458596120d6c51f453b93a622a44d98537133d149e97881c8892b02b449e44438bce17a44c642338aba376475482331d451066027819e87db07d4462435b87ca0e6c96a42d187ca0e6417c84388513070414482070c3a572215ec48724ee01640f442aba37207aa154d1d5090e0a6e02c812a84bf1604123425d81861abc203919a848f045c4c041fb93ea0f0c0608b1683c34c240e441cd9fce220419781e105624bf20e4c94d022f02b415480a506020fec1d9878503f6112c1e7840d0392030c168829b0542045c2f581cd29820c940ac8419048e143c09880d904be0782123c0ad014a0c041fd878103f60ecc22581cd160e0fb497082a9022e10342e1835b01f6296a0e6c2a9022e02b4052830107f60ecc22583cf0392030c150840d0b8647a409a80d92145072605680a506020fec1d9844b081a4afc3c082a90b860af408b81c900f606ec0b781df0f7a3f9c3d8882f039a125430241c9822e0294056830107f60ecc225840d0bfe07ec1f682a90b86149c2c882ab160d045e05680a506020fec95f8a3c814b02945da40bb87322d82052c0a5055202b412e80bb01861dec29d82fd0392143c1238117025f110c3de41178862095417e84130bd63f5c0f0816f01b204bc96e40bb822e02ea097c12f00de1cb4a04425d815a17fc29d82fd04aa097429d80a5022f17ac15485c31b42045c302453b8176029212fc7bd19d22f7212ed2970f11091e20982a907d217ac2e1838b2a624c44ac141c98bd60aa42e1928a822f0aa42c8807b082602b417e82470b0a0e4c5c1865716a502ee20982a9242a0bb458340a5947a02b405281170176097c0e491f52262039412e91b884bf029415480ad05fa0b9449a8b06839317fc3c480bb815a0bf417282a90ef602ec5da40e9806a4c9a05dc3ad2b164852052c0a5015a369451e40a5814a28f48fa9131191a4ee407280e9237202ec0e4425d82ae2ebc29d82a8839341342cc40bb80ea3e0c12f81c90175029605680a5064a045c51e40a5947a0974052459992662ec212ecbb5075a01ecac581c924ae02ea0e4cda10551029615481c9015a11cc052825d17a5105e8598aed082e2daa052cc71263e4c842fd869b0b3e16bc29e83c3079e03a405292db29f102ee15485c3015a18142878133026a039404e80bb237254e4ac1458588260e641234495813a143c09a42d18602030c16843c18eea3d2a155c2ab06b50c9e1f282ed25c90aa605682a913ba0c040a883b3197a0f3c24a42a9815a277489d8151256a054c1548bbd16762f142bc85988553277405680bf1aba16ec0a992b5173a054489d832716a6104c5838c19180e0aa4377850f24ca3252193c9dd015a35742dd8153256a054444d913b142610b45298a4314921bbc3cd8584855317043a884130bd606fc1f295372b861814154883110720f0443a87f927f60c9c99f45c98a1e21c22cccbc30b0a0e3c8d64585a59e2e0a0fec3a303f9144600d896c86670fbc19944f5a4b2420a24ac3010b31079e00781e687fb0ff44be428980020a22223c4130c4510f605d91508833155441143f387fa25521f6c3fb102d0d7e17e841880db098c0364033835200ca1aac325220d0cb61928e7e863302dc4664313835224ba175c7550ed109d627a8804848f0fa48c741e78026091a0eec52306a905ee1e58a58822f36940e840db8a2a4c64a1c40bd8a1e4ada056caad00db02b40f382eb00da036c3c281170bd602f460c817b02da4c6a0bdc0bd122d05b6287879118bd02f60f382eb01b60ecc0368785022e01ec0dd81dd028e108405e8bff0f4e30c205ec52108b2) (ReplayFast.packedGroup 6 0x214c47682e5075607f61cc912e83e703b42bc891e83a303b40a9863a81971e140a980ad013e491445980ad0196557c07681910bce317c0d1c605062a20ba0cdc38d235903b6056811717e1027e58381a30402066c07f809f0bd203b40e881f303fa161c603878518321704302816d13b907f641887b10a7e27720f9c0ed0346027c18983f31349068e100809f01da07440f989dd01da027c2c38c07014a0c4c2ff8581181e068c3c4419b813e0c4c0cd81fd122e0a1c12f89dd181e162c3c28942850f2c4404f41fd8336027c18992f1122d066e04f820101da07440cd89dd03e7107c2e191351769066e052809f062617fc48b93090f11027e4c08201056203fc04f832703361e1460c89dd02da07f20cdc2b101fe0ad204fc327065a260410080ff01da07440568bf1176a0f9417881f30fe21fdc43a87ed0d4215fc2bc819b0b82027c43289d9139e17244e4419b815a03b40e881f30fee1fb410086a1083e0bc41438bed242a066a143c0ff050d0cb6193898101da074410085e9015a045c5f89595065a0cbc2bc8911114a37342bf86050a1e1e44481432f81da0744100832d022e0cbc056432d822e56542f488a5065a317c3024335830a476a197cbf1124615e4a69891c865b109c4184327864e260407682d30de90c9e193864f13010c9e158898101fe1874607820101da07440a9832710721fe40f98bb4864f1a8435a41fba33a07ea169cd3307f90ac612389168347102432e40f1814a309a06dc0db17fd028e07880a50392187449d897b113e110c05140f1814a170c2df89d681db28f458380ed022e0d540e482d30346091c2c0832701e22d44401858b168103c6076820103460b4c12385eb064e25841fb8751083a06fc0e4853f0f5e56847f3888102e2162c9c892fd19a62db415880f117350b4e07681a3048e30644b089508347277419680ed03920b4c123832f181e068c2c58bd2865f045c1aa8cb316a50cb607683279622091a169c5271769068e060852103450b3e4cc89950a2a184204fc2f124e638ec3f887170e36155c9b2870f0d7e21d43d88c9b1fe2027c9c54295814a3072078c3a901e1027e04f863109a903b60768a3c83fb170496341f387ca1132076c0ed032e2c1c19681f302b2065c29b85c50af21ef40fe803d24763094674815113c907f60ac8bf483e703b419681f3032d076e0528c4e81db03b458340f188460cba076c0ed0b823064078891701da170c2e085bd03362d4c4c0835b12a1066e056815329a627ba076c9170b8a1f0c444820125fa03746ce87bd10ea03c43cb850f0a2e0b3c076884503362d4c60c8cd707e221c20cdcc0f052a335a076c50f0d7e1b043a985eb037e01b4056815317e21c5c2ab879309a603b435792a717a503b6287887501da2d7c5a3819b10e103b628788750f62137c07683f10ec207f40ed40ed97ca27bc07690ae859f3dd415ac0ad050f25d45f84201814a306a0f0c0a513c103c60788b070c3a0c4c05285c50a6e03743de87c310ea22240f085c1181e2ffc5a589771b3a4bf41f8806d0e2e1c6c35f87610ec607f6376921083c3037429b831303c236745fe8bfb12ee1c5438e85790afe02b45bc8bf5179a0eac38185db0c1e1aaa0f0c537039b02945ff40f191b2243c078861d122607f420e81e1076617ac0c893e30ea206fc47188ef07e215e4211891d02a614ec0e68f3283c3187448981e111f907f646c8923103e187448981e18322238c18a87ef064d0646052892481e30c4c44e40e1880a05dc80740a5832203840cb80f10ef61d5c0c880e1007a065c0cc8781014a2fc42f38b8303c207f47ee8bb5121222a468688b683fb317c8c3860483c320e43fc882f1fce4804513887d116d06661ff81fc81c303845a9419181c2066408b835503a2283c0cc811706aa0724070819103c225844dd858116ba1c142c38b5883c3045c4ac419981c207440cc8033141e1e04070819900662c1c0c885eb03c21dec532900311c5066607081d1147a03845838191082217ac0cc877b03c20a1c864820120060bc42e280dd0a6e0ee43e08fe70fb61fbc15a820b18d60b3c7ee89ee859f21f45bd428781c22c1c0c8819903c20d545f881f38af2056448e41e18ef606440708b0711c243241008537137a3f745a641998bd600f405689411b7622420c8c0e10f02064408b8355166506460708781032200cc59d419183221554070878112de2cec0ac8598832303843c0832d17e202b44ab40e181c210b418981e10b86160429f87b910fe26bc1cd8961226a53c41dd82e529c607cc143858727161a5c137819903e23cb44fd8abb03222ad20ccc1e1085a161c4d785c3226a10442c082cf18b2066458142cf935e078421685c3226a10444b08a00850f26bc0f0842d0b8644d4208853f0f621fc437489610b020384143877b1856294c6a58b94832310b41cd8465062503862168313035203841928781135e0e6c1698433226247d40c885c30b0214fc89a94f1181e2fc43d983bb0b0e0cd43bd932908160b3c3ef94fb0c4640b43728584832303843c0842d03520b4c8fa91310866070c18983250eae1dec24a8c0f17e20cd4994819108160b3c81683e10db630dc2c2c5d91ab512562c0842c85a726bc21682d30b8625842c094f117e2126c45b42d3885a0c4c169877b135e06a40708325092a)))) (q (q (ReplayFast.packedGroup 6 0x23603682d30402006c0cb80ed011a339444587f907263632046c01b032e00f408b803310be23aa036c01b007a065c04f8617176900ce0518033003600f4052806d2476294a036c01b032e02342e1806d01da02b40e8801b032e045c45b40ad80da006c0cb80ed022e00f404f861703e622ba052c01b032e023403681f901d9023604f801b007a065c30b80a50bfe02343c4403380da006c0cb80ed022e00f404f8617006602b44d089971142023491d8415074e0b3a056c01b032e01b407693e31706006c0cb803d0066027c04689ee80db01b4051c75d003600f40cb809f0c2e076a036c01b007a028c91d806d0036065c08b803d013e185c0528927015a295a051c0a514aa01b400d8197022e00f404f8617014a028c49380ada1922f22051c5c30036065c0768117007a027c30b80a5011a028c12f89008147006c0cb8117065902363aa819880372d4c00d80a3011a0724056858b017a334c5e940bd803648bc05140ad848e023200dc01b1831028e00d808d015a162c2c38581050e00cc065806d13920fc42e081c90066027c290845910e221cc43f87f925860c9ca3880a313821c1c37d842505fe363c30194d7133502b6168808c814711f4acb408d803602341698c190b8617a41af408d811a006c05280a300da0a54a6880ad181e03c44018984815b02942c08990811b02b404683b30561023600d82d3011a036c05e81910b8603b42bc85e71b9a18140b68c06832303b42bc809f178a166c8648a53184a07845ca40bd81da15fc2bc8919123a02f448340db811a0b4c2e180ed0bce02b400d809f01b6068c0c882fb07f652cc80e92bf0a59068e00d82d3011a036c056809f03220bec1fd94b3257e22da0c8c01b03b5036e49187cd17f9023606d808d05a603b42bf80a503222f5c05ec5c301da179c05e419181da15e407840bd817a1e4206dc01b0529023616983ef0b8603b42f3801b014a023406d8190811b00cc0528c01124e079404640cb80662792051c0330626028a00dc785013e08040e7801b039209745da80cb0b86105489a83e5022e1d4c4a3896506221ba41c682672939032e10081cf00362ed406581c9022e00cc1a589310e06162c19394711391032e08b80330b02166c15a892a8037073c1008bb5082a032c1978bf10036170c89a833480372ed410081cf01960f940d187ef1102315438a87f70fda17a4019832f181e006c2ef8bf10bfe0cc4381853528e2154c6ad8035224215cc0b1878f1442004c2978cd7019a181494e9594865f032c2c0859b12c9032e06580ec839f080419785c3039e045c19f8bb4856b170c20a9135048d073e100832f039e0ad42e1833f882a44d44c043358c1a485215ac1cf013e10a40198ac70bb61c0c15a8c0f0a221ccc29a833e856b16044b741cf865e170c04f8429040202b4076840704aa15fc1d5835506b6176ca6981cf0e061c04352914b0c1e177492e95ab04260ad419a8a2e86b725d40764355815a0eac076857f080e0d542ed81cf0e061c04352914b0c1e17745d04355926603b21a5c033186e0b42197c09f085200cc19780ed181e006c2ef8733066214d4381833fa8e256946ad803522d6058c82c91f6866300cc61c432f80661604498857f0af200cc05683ab13b2101c2ed8703039e1c04352914b0c1e17744e5432da1920642193c03313b50b4e01989dc85a3045c16841a38066068c42342d1806624da158d019013d0a1e01989de83c306140ab834a83470e6c8be40cb8b362e0a036c1e1006701b4065803316a5032e15881a3019601b4189809f050e08042f492c30fde22049738715147a0b442fd8f4122410b46077875e850f269403642778d2e09da0d1c0cb00da0e6c1f2933f0fde17ac10082b109d20c4c04f81a31705032e5da806d0b02303c1698a3d00da16041898c0f0b1607341f8828705622e0c5e983910622032a158cb1100d90a1e5da852700da0c4c0e683f10b8208042f4809f1622068c41788730c0a1d843b1850f10c6335a065d1a70f7e032a0e6d0a91769068e4408fe72722521497e8d1301b205bc35e87150ebe1b0c82740cb866251c2036c9810196068c0e6864f00d9074620a93b1191e32c2036c28703a203b404f80ad248a0ac40368151142a0be41ae42b185620a1c0e88415013e02b492293b105a216fc519815f14190b4604f80ad248a03b4658871d02a22822158c2870eaa027c056924503821edc507428783a2027c0569245276220fc9d941f3814a288c51590970d41074604f80ad248a07cc51341cd814a068c04f80ad248a29020d1c64f0196074407681cd27c6068c2df8b7883a3032c0e881a3039a10842df80ed02a20a1c1688b48850f0c543f741d1813e02b40e880cb1756068a0e6c1a30b7e07320d1c0ed050e4f8c5c18287015a070404f82b103464acc6c041a381da179c0d142b1850e0ac404f842901da02b412a8153056a145435a42b5813e508ca9b833f0d7a03646cc42b181da0a1c9f18b83013e02b40e880ed02a624ca143c287014a0ac40a88b60856302941f28bff05f239f2143c0ad013e029414381d117710a1e07680ad013e2dbc12fc0a5175a2dac28a885c83e72dbc05641d185f634c2065c247112e027c0568b6f0196054447040cb813e02b492281d1019606440a980ed0d8e03b42cd841507ca027c15381f30af2) (q (ReplayFast.packedGroup 6 0x1dfc0518153029e4b2c03981bb00ba036c07880330f06101402d9205014a0b9402a85d71fb6004412a8ca5054e070430380cb081a492408b817d057228745ba869d170905f660e868d04c22e1a08bd2cb0376016c0a9864d177903c61ab84cc81b71d1c42640cb85c647ac8109253203e0c8c36c871f0bb9029612a829d219e0f52051c153017a1e0c1d592a90bae00cc2aa81c1014a3f740a780a3061a032c86593d103760624690903925ae11cc0c840cb87561dfc078817d022e0f1c93c40a3817a02940a78fdd014617b43c183ab006610a495485d71082147c06d85a90412096c05a901524f203641e2830d0196065c9a981b307061c54973888510ea07346bb86231c75065e0cb81a30392073e44288751aee24720e4c9110f763ab20d1c2e11155065e17088c881970c3447c935303660e0c38a8d9d1449029605e878307564aa43bf85d70066029429580cb0d6e468c942830d02fa545c87a93d126a606168628d6a82fb0eac21480f105b20b7c810901f252a1c4c3a7837d0376053c04040cb814a14ac05185ed017a1e0c1d58033085215542028255259608440c4951f03761c543a092a510b6013417282e30d7a1dbc442888b10ea1fe406583e528a5032e9e185031745029605185ed017a1e0c1d5803308524aa43bf85d70aaa070405286b72346032c93c814f02860f141f183cb058250fc942830d02fa036481c8bcb032e07249a981b307061c540d192e7110a222c43a87f9030a35dcad786231eaa42e20d1cbc5144a344c0d1888483931e0c21486070b721b741c1816f039228f420a81fc839b0b8455f41c9976e289490e87bd034721d45988d7710562a1a0cbc3ab287e4aa481c830d05821e0c35b8429218a23f40cb860b0b4e24640d181c9039a1a043a7871525ce221443a8d770ec6172c48641cd875610a48a9846f21d2132c16a81b306fd072639492a283471d1c26041978c0e16e436e83831ac635aa0bec42901360b6416f868f1fc5032e05e85d700660eac05291a30f061adc05185ed08524aa43bf8555290e438c942830d29120b646c186bd2042407c868875b019605f420a8773110a222c43a87f9030a35dcad786231e01061655f8da9080505f60be8bc507e2289468585c7177905f65e295af1aee21cc44092fd144d032e0198429061a0b642f681c111fa10543b9888510ea07541bd803b0f420fb46bb8918814b4b2c7ed814f0166004416040a382a60eac05e877f0bae00cc2aa81c10146032c93c814f02860f141e383cb287e00540be84d9202a0614942830d27a202940dd93530323181c91891970dba350c2a041858756147c104830d014a2ee405d94da83070b844fe417d817a032c05187830efe05b635b9285061a09b456040cb817a028c1d5803301960c3408b81892a0e03c208bc143018d03c6214821122be50fa06dc14f02860b02065c0bd01460eac954877f290e438c065852b250a0c34052939b0ded032e05e92a90146521c87180d10bae00cc8d18783075610a43bf855503824a14186948905b2360c810901f21a2150438993310bca181c61883f1148202945dc86f71f0a000c2648741003215742ac8a0706563caa052c90105c2232a051c3ab006610a420292cb1fb6053c059801104220624a8f82c103761d0442d828b0c8d00ce0a8803316a50236a15876080670c9405180332552355c04680a50efe036c173815315ca2c4c15c8ad4814b023401980a31aae4aa405286ef0efe35dc439887911021f7c18e8ad119ca2bb2046c0330146355c954855501960234078811705ce054c60582b916f9045e078808d014602940198d5725520b9ca878b8281e3028c0198d5701e2054c5de40f18066028c04680a51aae17dc542857b01e221045cd40f1974a4c1448b40ed910607b406ec3c326ad02360518033064a036a019c01b160a02943ae80a3006610dc3c4801b2772027c17880dd2a1e054c6114033803602943ae80a301da1e240a9803317060234672888510ea3012019c3b3030a00ca076c01b0f022eca06ec01b170102960518325014a03749548d570f061dfc06d8adb15d62c7c17382b881bb006c58280a5814a028c05e92a91aae1e0c3bf8bb705e2307415c8b8481b747146ab85f7080a4b2c7ed8153029e02cc06d801103060aac69f93df00b206ec3a6830b1209036e7ee852a819744c40be843323ea1d5c2eb85f703824d040a982b6817b006c60a40a58036029446d878311ad0296052809f01464aa43c1877f11e2401c15c8926814b028c04f8d570f0623fa051ca3d02a602941f880a3122e02f420982f9087e1fc443a8d77160102b63d58a468147028c3c38bb48147006c52680ad02a6029404f806d0146006c3c0841d01ba17bc6bb88731fce22040f1855d1a2630ba052c0a51612073405283e501b6032c2f6900314a5032e0e683e5014a032c3bf8c1c81b7029449140cb8036248452780bd8bde400a052c0a5160d02b600d8b04814b1e0c00d81cd015a293400d85ed07ca0292056c01b039a02b43bd8a50815b006c1f285ef014b400c48a40a38036308a04fc01b1229023600d8c1680db006c5d9403d871e39e2019c7c90b3a40d454081ba8037080403684150036065c07682d30b860fa4046803319ca1c74442888b19621ec43fc9563022210fa019c01b007a065c019885f1705) (ReplayFast.packedGroup 6 0x3864ee80e101ba1e0c0838ac1186229540618413188a02ec34b8648820f2ab43c180c3188a1a5c5a984150732192460c40e18f060382078d199180d03864ee80e101e2306a07ad299075a2bfc4ad8b7881e34a641f48b07075a256c5c140e1983627740708a3d073217b420d40e194262d7c5a58a7127c62cac8da8acb20be1ebc7fd40dd8ba6361206dc5d31ac1032e96784bd1a7902460198c0f2642061c98f8afd29d20f0c13c9278800f001c5da40418066303c99080dd263d001e0198c0f017a175c05180072642061c98f8afd29d20f0c93c827926ad001e0198c0f017a036c0a985f310824e7c051878314e61dfc003849b141e19043f88875147235dc51f4007817a00cc60785f301b621049cf80a30f06001c55780e114e21ba45c14007837e02f43bf8033181e17cc06d8841273e040c0a780a30f0629cc6d487ef1fce220400380411a5e52149c88d130a7a05bc06c87150ae6032c82c800f01221d341869285217901065c38b57027e0e3413440079b521fbc7f382f716aa2e1460e9171290a4e4412782510082001a06dc0a3017a1e0c0a980db13f228fc42b8a3081b729cc20980db155e03d4070c1d30fe1036e20982f728be1fc443a8c1916a6215c6bb8bea8197178406380150dce075a056ce231f2e043c73640a5820e042c0898dd2814700f43c38033181e00f45b791e70766050c0a78405038202942228289014611cc05690350b3e1674065818b1a2e09aa065d0dd1ef60f84151856d0db634243a740ad82860704059912b0dbe0242051c033181e00f45b78143029e34cc05193a0814b006c01e8b6f0066303c84583b302861e040a78fdd080a32f41e780ad0a620294059817706d6542407d809104d61d040298503055a2bd2056c3b30286053c9d080ad01664ae490640ad829e10140a18cbd26160f3c9cc40a5a57a4832051c0f9267100f60198c0f1fba053c052803c80ab3bdc77282311dfd00f60198c0f007a1cac81d8788807b00cc6078055014600f43c4409186d6005498585730376120c8c2403d815a4f248158573262a050c0bb80910079028e0198c0f00aa02b49228255029e10143bd85f9086221ac8168f4b0ae24f941b580a3267102b60a784050e66063404a92250166075a02ac033181e015481d872b029e3f743c480a58bae4454965800f00224e8429540558066303c95d80f90066303c0a7933906d615cc98a922500aa4f940298033181e3f74295830b222a1bdc04f40a384aa10140198c0f038210c443590cb21c640e4362939705aa03843cf91450d6217843704091831601642b94055829e050c76f403d8bc61c04008848300be01541bc803d131101562f182550e021d5420281c12042416c4c98091058e525a01ec6f90ece48b4312403382a202f43c3803d017a01547ee8783006604543bf8b3311c22d545078a6b16ae34ac9f187ef19322c9202ac03d011a015405180bd00661dfc0528a0f029e05e2052cb61062a21cc63f40a3817a00cc652803d141e3f6c059814f25961dfc5b08b5527c62cac2148211012a3f9438a82e51c7502363c180bc80ab2ccc01ec0bd0f0e054c05e803d1fba00cc08a878301461dfc02a808d01e200cc08a88eb06220e34a8588b280ab2ee408180cb124a2e1c56e838d04c202b201ec153017a00f402a816d0f06028c3bf80a5011a045c07880da811b02f43bf80a30f060232052c0a5178d05b601985f7085e06d40f640a59862040c4928b8305f209843464055807a0e2c05e8783014600cc6528153014a015408b8b83224646b452140db839e14a2052c0bd02a600f41c5878301461dfc6188b83235a309a01ec0bd0f06028c01e80a518ee054c06d805502da03c40be838d057246b4311417d91da15ec474416d82fa03c65c1912309360ae206dc0bd014a31dc01e80a30efe2f1c942830d07ca036c0c140cb924e2b0c17b80f0814b02f42eb8033007a468c3c180a30efe054c046830d01961054052807900e605e40c886bd02da0b7406e82da82db08747f486210c3219d43f040a5806606ec0a78143014a10542aa8191034e1af41ea40cb817a1dfc05187830066054c04680cb00f205b40bcc5f7232105b61f28a4101b717bc0bc8b828197155401980bd014600f43c1877f0376053c0a180cb290e05b2065c1a7014b4e947c0408d977201560468bb6807b02f43c180a30efe00cc65292cb02a6029402a8051009a00f408180cb03221af416e82e501b506462f68773110a21d408b8d771706448c52141179706448c52940f19732098452b40cb81e22fa42bd8c28807b02f40a98033194a1e0c051877f177200f4046d3c3182621ca02ac0bd02a6029484f92cb006632943c180a30efe06ec02e8055011a0b9406580db85722e0a065c10301b61a341308b3516e50236081805d02de427c1ea86bd022e17b43b988870fc620945c14055817a4b2c0dd805b02a6029484f8fdb006632943c180a30efe2ee402a828b007a0fc44fb87470196172c5c18bbd0dde0232065c64d174d00f65b4803d1451015605e92cb00aa00cc12a80a328d20f5420686bd019505f647891231171045e06d80f19706066c61340db966a2fa2065c0bd02a61e0c3bf8bb90bda1dcc442887527862e8c2bd8bbe814b02f40a781532596028c3bf855500e606ec02e80db01e21a044d58555017a))) (q (ReplayFast.packedGroup 6 0x172c9fd86e5170627746248c0d16a5053643a8bb51832172c9fd86e51c5a301c8c989dc81b7083496082fd06020b943bf8bb5147a0e7c1db87ef1fce560460785f301b614948a682f71a5e05344f840db841a28f41808bb5073e0b941db87ef1fce560460785f325be1e0c00f8bd300d6058c131812301b63d9c8bd93f684c739043a68df082c704a46f88df30e9a129c6fc414d863e0fa421c80e18fe21ec48cf40db803e4884055c20317d9022e29180da803f4b040708163006a007c30592df221a43bc02193dd24aa434ca4781670c3204ec1ff834f05ee1d0c642848d05f5007e143820d05fa0c0417285f50be6007c1c58a3d181e111c65c8fe70fde0baa00fc01f0be6058c143820d2582022c51e8c0f02e6375c0d88e92811700d407081a127ba25ac8878551025a0ffc18b828b069d007e17e8d510be6058c143820d04c603fc091811d1ac615d40a684df188a0a340018281003e3a7c0d78f10803f28f460781731cea3a5c72b858322aa007c04580aa85031d0c091814d188a0a4414085f30aea0bf46a885f50b5a16ac01a816305ee0a1c96080e106021d243a6882d07c21b8c21a83670cf20bc20a6c5f3029a1d0c2ba82871ac60bee3008c0e829b058c0218d3b02460b0408e8e310be60a1c6b182fd0bea167401a82f7258203843a7940b05f60ffc0a6816527c25524235878d224d0536021813b029a556217dcd3b293e191a17bc59f24310bc63538c4485d70edc5da42e1a5a63112144c74d06da3b3a0b1c5230a4a41bc09392c101c200d484f92890a9611ac2e8861b0c0e11cc12c82a307920ffc2dc816300261372143c0e1038617dc14381270242148c29290ab03d607bc83783cf03ee10ac27a91b70ba2002c9bc853505d645b2143c5f725820384143910d0c1600d49ee9071110607b408d81f6850f192c01b90ef21d508664b1895f12ad0836070898083ef0f0c9f641178c860862078c5cf1acd039608b81af0362375a070c0bd01ca149416092c101c20c0407885491d06167c5a282cf076205540dd81391e0a3a1496d8e3081e30c045da80bd0f064b0417e82e5063e27749e78c1881cb0c045da80bd25820a1c17e82e501ca2c3c4f284110f064f3c61240e581e202f40fb92a905120fa417e80e523ea083457b8b7117ce256c5f0420d8af6303a0fbc289050e0bf407080bd03ee2fb4172820c851303c405e92c113d615ec4e541f781ba0b82078c0f1017a4b0414380e105fa0b9431785f325be2fb484f81f70512272c4d9844f0762422c967895d17050a2631785f325be2fb4106c31f07d210fc3f887b123a107de18f8bdb14862c3c4f281f7166a46d41f485cd211a309c21f877d10ee1fc46128b8b10ea1d8c10684e71dd103c617e82e5050e02f496080f505122d4c4ee831f01e10ba68369243002200240dd83b102d50b8629180c31ff20adc096938f25a50a1e0ac815306020a1c16742db9d0a220a143c287036a02f42f9853519090a1e07080bd037605bc0a982fd06020a1c3bf8bb508f61e0c51e8c1b0be23064ad089dc850f0a1c5da425987b6096216ac5d101790b4e3bf82d196a6289c5e38b671cf22f0a070c0bd023a048c094806f058238c4826807b024602f408e8129058238c487b8139027a051415a913b04c60b4416980e085a3048c08e8129017a0b0471890f702720c0403d813d05a20b4e2f9866d0ae10b465cd8bb10af62eba167c0f517690b062d091e08573489488a42b78ba6524496f42b58efe02f212bc257015e026c26d8cfc850b103c14242b182a22602155c5350a7a05a214ac09b21ed03962a480e50242471478280ba85134c8463881210b3e43aa143c1530d36056405d427b8a9217dc2eb8745029e3a1468e4279aa823cfa135c5f7229909a608c90c284cf501c9ea821c84cb1d046a04261838a43f41ba8f4e84bf1864a36425d95821d945ff425195c228d2127c9a92542274a126c17302ea287a123cd57017908a607a83b4843300d42374209871e0cca100c4c5218d079625281e483fb33cc1218229046a090478d8ee91daa224c6f941f98ab63c92079cdef01fe3b946da82251da252f4a5d80f31b8900fe2f781732b41006e00d803e83e7006c3e541e5803647720f1c01b14bd078600d858e83b7006c2c941d5803614720e9c01b0a35074600d858c839f006c2ca41a380362ce20cdc19b0346089c762855b1f6d07367c78f6b04463ef20e4cb270ab608f466341bd999e156c6cf41a39efa156c758419b8dae3d62026c04d26c5065e077946a8323023c08c94ca800f054400341838be621020bec5f7215643fc6aa416d873e0e5c473413f8786482a08bcdf11d2606ec0d68980822b006c35b8783182903d605e80bb8efe029e3c180e113ba03d40de83e7185a30c45b08751017629541d6929901ba562c5cb8b1d17fe0c44174824d014e1a7c93340bb96c2098c20982190176148c17981f525ea098476983ab172d03d607089dd01ea30ac5ae811514920eb494c80dd17222c543318bfa822b173c5ae826304ca2e440fa839907564a1476940f5822a03d494c8a3c81eb045460c811701ea037451e40f581ea281457f83ad24d62b6207ac415037a0f9c13182e9049a0e8413d80f4822f284c1d680dd165649ac5a541159832105418a879481c30384607410faa52121a083d41b2909) (q (ReplayFast.packedGroup 6 0x1d3c2d885b306761c4a1e0c129003e0f041d9c3b31ebd0f060949416834f1d042b640bb817a17cc1758305059a050c2928129024e04840dd92790316053c1e183c7002a11dc2d784db00c20f041714043930202f426e801f011a010c093812303761514158928502a61d1402e805b01b61d1c05d868107a902ee091801f24b202ec3268e0a8177007c35b8f4c8087260405e82eb060a010c08e81290582159c87b8143011a02ea0a3d12924e20d5493740bb80f60bac182811d017a04a4160856721ee01bc00f953f028e03d423d8bb68087260404682eb017a0c1426e801f0376394409c81a7061e017402d812d0a4a1dfc2bf80430b0246ac90d8579017655d49c445818e9e449c235849280871d1c02184928aff0ac40a9927907860f1c1719295203e40849fa87e08af7407c1714579803e1adc29f8f4c8ad302f4160811d024601ec03a856706d611e21e0c2c707823d2c9a286c88aaf06ec1ba81391131137619182eb0609118e30d846309b9152617589c08a7f0bac00f8101951604045f6453b87d21c9229bc4231be9145e28b8df889334964594813487cf10541f344978c12126424b4531831a14be399922485ff0bfc7a28d3888eb095421487b718f91196275854e86c3109420d8e24851f11d421a846484ff156477d411380ca30f46f78c3b05160a3c13f83611d9d0076089801c8a5b196c0e9452986ae141a293c22d1dcd1486354855d0ab23b220b0d05702c10c6e18d86fd059514762138c0e872f0e5c5b1432d8432257c196451b880e372a28bc4351be514563a680da8a2737d420d8df2806700cc60744ed812613b217acc0902d50bbe17782f514c1144605e87870a070be45da44ff85f20bd454244f585f22ef2276c4ed09b913ce9c7846a89d313a471484251f4913a620f842d1c4d13563ba8c648887209c0ed41d383a6110a260c045098210e2269c5f320e9074e43781d2839f151c6b79031039d130643781d4892f125c78d43a784d20e9a259d1d50d1204ca257d585025912b62fa92de895337c40d68e92863f0c7c1ba44a79a9a47cc39f9042894b1ddc99343f587ee0fd44d344a39ebe4a4c88944a18852313224fc573097a0ae224ec3cf298604fa0e2c1c7038a34fa24dc3ff229d124e2498f2508363c6a24cc435080e3c6224bc2ed1e5d125617c83f28927108c21a8f16891f157474d447b97da27745a98a8b25da2ef2150c3ff054111e62f982f70cda0ae223bc30f0acd0b8617082b688eb3e8c20d8fa688cb108c7cf44578722245a0fcc1f91d35088640a840705da3e1c7d182211ec511567da841b1f71113e247867c83c3123c0f041db891e076a0eac48f03a9074e24781d2889b123c22b4447891e11520e8c48f03a1073e24781ce888b123c23c4443891e11da21cc48f08e910de2548bd2886b129c5e9406980d22f4a219c51317a510b62578bd2884f160c5e94425893e2f4a211c49d17a5107e24c8bd2883b125c5e9441b89262f4a20bc4b317a5101e2568bd2864b0044192425987ba096215bc523056d05f60ae817c84f3128c90141e5a4b209e200ec01d03c909ee0a1827a83f7054c0fd435b8cd20d6a003c0ff000d100eac5841687fb0bc437f42018c7a08021fdc00921ad0fce70d869c87e30c8ca3f43ef8cc24d221f6c5d7004e219a1f3c5f10b9e328c6b3437b8c7a4ffa176c4a117a5078e17982ed03c50d7e9c7837b02c90c2e3848fd884c70d7c131427da24214d413e4305860a007c18543e58b122f4a1eac52500f60b340a9814f08de4e4a1ddc52500f606ec06d84d100864c5a1dcc72720450ece31f9380875f156c2ac8ebe875b3aec2ae8fa8820f0974083825087531a4c2dc419d8272067439990fa80cf019c5e943a782b2427a1d0d0ef22290e4e2b1856909fd043633b805f0be61232052c0a51ded02b6056810d1b910e4617c82ef15d1067e027940f21c2067a1c6c48724ee06eca4743838b6616bc2b0856307110dfe27984dd012e04aa1afc1b106bd0df651e8173181d0dee009801101f90de6861813486eb39042688bd286cf289c0b98bc286bf06bc6f242578052014c8ea85f306be0ffc040808325be051400a878304ad0d7e8c28619296d0d76000906f249e13ac83a435b8976423a086c113021a39c21abce03053d01ae0358bd286ab449c9df40db899e036c5e9434b875e2f4a067c0cf29c10a4673d82911d210cfe29a916c866b462c1da8df08667518c9e8433186163294186432f9c4215746ed432d872e2c820d1c39f073a068a01ed2c102a200f2195c5f305ee0182193c5f301790c9600993b686474a6405e431f80fa021402984c884d31494134431d8be2281a04cc09907c10c567ca855b1d710c4e3e28488860309b45564269850201ec134813285ff345468c822b18810bf60fa950285e3175405e42eb8f0e02f2148c5d713e64d72143c2871d8206b47194287835e06c46f1428180f6149409a42639d8606b471a420d841a375474582251d1108361068dd1044e373a106c23f1d0d058e3478508829b3b64abf95051c31036e06d84af095a126472440db9c9a12cc24f8fca803f02f43bf80db003e2fb206dc0dd01b5007e17e8301176a08341cf80db19aa007c1808bb505ca0edc3f888750f621fbc440878325820534607816323a227c20b1c301176a4b041728ce51832) (ReplayFast.packedGroup 6 0x1bcc82d811d07860f1c0ae91a105c5046e05e85550076137474e84270a4a358c0d48dfb029606c49f38f0f0e9a133a08ac0bd0d2e14fc0608c44813702f400f86b704be148c06086f3013503aeac083eb01cf3f9c3f795508177039c2be803a81130b9400f82eb0076010c04680a707ea022415a82e5003e0bac01d8043011a029c0b985ef017600ec0b985ef084256842a440bb81762a3c4e3839d03ea173c84295a081cf0bac5d740bb85d60ad459f40a7976e29cc044cf3b1a89010e053804309ba266c3ae80bb0076137400f82e50112039c12880eb082a040e5a9877917d903ae26e82b51481039e05e84dd0efe295405e80c1003e1d740448a7300760b9420a8aad16a60e6c21d87f1188a1f543ee82768177010c05d84dd133502ee01d84dd02be15f451c40a789ba02345294043811a022401d801f05d62f8c26e82e5073e010c51c93551ea5010e01d839f003e0bac5f184dd05ca0edc3f887b123a23fec0e58a37013a010c213409ba6f6121406d4043803e1bca01dc981017a00ec291801f0582010c0ac80a7013602c425383b103761ab4782409b82b2029c175809a814f02f429182c10ba6048c03d80750a0a4b4c7fc409b860a02f4291812d03e203ac782408989ba0bac5124043817a00ec2e98523222a0bac021807b07f60c1404480c102860c3c9a54089808601ec05e85230ba644540448459017a010c03d85d30a4644541fd82eb01ea12b426e853903760e2c1d582d08113132c99384d100ba1d340dd40438086022405e85230582174c17583050e8207c43a681bb0136318c3888094813702f429185d3222a077407a82eb095a13745b38b53071e0b42044c0bd05d60222021c0bd05d6010c044c11d024601d4037830505c244b48264043817a174c291911503ba03d425684dd05d6036c82c92770d1206ec1c5830501760b4201dc2eb017a26040218115011200ec04d85250252048418292cf01ea029c07380e920b202ea074c34b236e0afa073c0bd0f0614fa05dd2a5238e49dc7b040a78012121c01a834a813702f4160803b01120bac00f83ab0f060c1420584290136029c08e80e701d641342ab40a7885204b42b3807b21ee11cc130409b817a007c08d81232b0a155c06d81bb209a44346b4810d26d900ee04480bd05d6007c93e809b060a10a4053812307561d043c192cf297206ec7a7840b0d6e03d4016816b0a7e443468285ab00763d7a053c2eb01360c140448429017a0b041d587412a3e52e47a780bb025a4b3c05380e9061d02ee08e8294814f007c05e87830d6e0eac21487411e9e04b49678799061e03d40ab81028137022405e82eb003e149409481210e820c14214877f259e0eac0539295037652e41718cef0f06102c29f84731a0a00ea044c0bd09ba0bac00f82e50bae054c04d81550cf60584815927902860f141e183e3078e053c1d583050d6e50fc153830f002a1dfc967812d0112079c29290810b5e136c84f91ab0e8202ec3a382e3254614fc348825104ba082c1098625073206fc20987530be2189c22a843b0fde1fd444087cf0ee61dc412486870daa196419481f504a61f420b0c09b1dc5055604d80bd02a60554292837501b63b8c0b041899d52379c1128eb282c30b340969189029e0cf20aac0bd0bae0704175909f06ea0d2c093812120b249e418283c507860f1c1e582e322ae471c00785f30706427204dc0bd023a048c094807500de49e40a182c1002a0f1c04d41158086260408a806f0252048c08e80bd05823c141d183170136159c1e781b30c2504564c0804307460ac40dd815902de06340c481b503be46547fa8f0502aa007c06d81150cd643a41fe8161094a02ea0efc16f003e02f42929277022a02340b080ba836b0e8c05e81bb031a056417581b50a4a427c93b834b0e82128418241b587460bac0da80db060a10a43a0907c836b0e8c0dd818902aa06340ac801f036a4c9c133846e836b007c15d41038a7e02ea021c043017a260408181b50a4a049c09080bd24f20f1c1f183c32056054c84f81b907160bac182877f0e9a007c35b84dd05ca077c1a58b830a7e094412e9059081e0b8c35e843b1fbe4bf20dac981017a010c08181b90562175c1c584dd003e0b9488a860b0bea4a143c1874d0d6e036c08682a5170614fc128869104ba103c73c8a7308760c4455d82fd0fe1040e021898105a6040c05e8525222a175417b807b003e1adc17480610e9a13446a682a4820702f43c182d3008626043a680bd036a0ad41d88102836b17cc29a81b51909040e0dc801f0d6e1374172909f03be14fc12786910206466470542e9817a44542dd838b003e0b9429f824f0a7632041db42bf857e108c20b8e4a80c317cc820806117b10b4e0218981017a0e2c26e82eb076208a416942bf9c9e10947e742bb890e1a2425742678c3212348c484ae83bf077c72184351c9d077e21b84171f9102ee84f80ba83172fb494f8c1882c3137400f82e50a7e0944127853b082610fc3f787f11fce1ec42cb81de813302642dc40bb8176392c20d8e42817710dc2128fc2808702f44c0801f008602ec292807b25e60eec19583b2817702ec05e85f305d60c140b0911705ee15a40c5874105d215b20c5d09f06e9058605e87830be60bac18281290376062c1e08267057e41040b082bb00c2188430c8c670cd6))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c7a8822519cd068e12a84050382440421483e106c602f49608097017a34d4607949f0c0228848dd4185988209c462e417d818a3f6a0b6c719017905a633781618912007c029829a82bb014c0278738829f053c1b08f9e82970574768814b1edd05766a98241068905563a68721029e0554120822b083a3df20aac41b06e5053e1b084371c4d052e111823b1c2104b61f5831c822f007c3348ef2822b527c2558374822700248f74031803e00ac01840f78016002482740ef882e3e9a076c1b3292503860d88cf0818f018c0d884a8817f045448b40bb882e101c71440b99c5610b47d540b5885a107c1768e3c8147427c23584630a9d02860508dad082e315a050c42d080e316a018c031026902768328a9d0142273a035c06b1bd637e411c8dee8133095456782d8812f05440514091a7ae0fba036c099075101068a58388807b0ebc1d6402f817a00bc01e8091005e1784875802f1fba00f4036832502be4dcc2f08041105249e405a8d5502ba04b40e0909b0a3e13e41e68097110601641a5874d0e8e0b2a04bc5f70b724cac02e854106961d3418d406d805e3f74123803d0bc201044149279016a366c173830302ba462c09685f703820ed48e2909b0a3e13e435c85b9018e05a429a8c0f00da220c02e80bb084e0862036c05901d501062fb83c303da100420481ef079600bc01e8fdd0bc2091c0e081390296471428f80bf00821aec077809701c20b9c83a825f26f6053a020c02f007a10041e185f703da04e40a5942d03de03dc8e2851f078e04b42fb942d062603aa01ec01f0a4603044fa81fb1b8604d41e186bb004e3552017c247005e02f401e85d704f60102017c0bd005e26040a4815b00da007c63a8e8505b6303c0cf81330a4a109a036c02f029246fc2009279130204b405f806d013a05dc05980b9110603640688ef71bde06ac14840d18a22245a05cc12d048e016c05c851102da3b9c1158df0817304b404f409d80da02fc096802f02b6100493c8981048e027404fcef7036237ba036c02f048e1e0c8e280bf025a056c2009279130201b404e81b503bd01b61a1815b0292057c20092790bee05dc9ef8fe1022e14ac3a684cd009a0174441402f9302091c01780ff0a0601b404f80b9076a02fc0d88ef6817f091c19840b9930200bc03680ff025a091c2818ccb0369027e07f812d048e140c6f7809f19960c3204fc3b5039637c2036c247005e140c4c081a300da0ed477b80651be20fc4182406d9302091c0d1802f01fe05f4036809f00ca37c204fc813263a509a036c42b005e03fc0be898100da027c123850301fe02e405f8065187a4ca4607842b038202cc1b2811328d6259a05fd11101a20c0c1448e5e817303fc12380c50619027e0be802f01fe10ac03682470a0606144c0406d902600948ba81e8805f05f40178161017900be017817d048e01b4062932d03bd01b604f812d005e05f44c082470da60ed4036948701da43d483c8f3721f101b604f8247194a05b4251828b1ded00be0be815500da00bc04f409d85ce43d47c0402f813a091c11b8241048a02e4062802f043653f205cc241046e1b4c1da872f29763b4a036c32302fa02fc0aa8063017201b43699111048e07d2036c32300d905560be8155017e0c8c0b0806d83c601b20b0c0bf222202e419182470da605840fac3b5094505564c08247013e04b40aa840519960cd40e5c39f0659055604f812d048e0b9c076835902a905f6123902b02fa02f47ed812d01da05540e580bd1fb605f4815824703bf0c347fb41cb817a3f6c0be812d1302091c0dfc503036b0c340c2c0651bdd05f605e902b25821adc942801f04da4b0455641619026049446a888282bb0f4c6aa415589fe0b9494281550e9a05720aac15502bb1adc0c24155876a0db435b90c5054903b62eb85f701d9053e15e828e829741ec2a5817c828713ac01a854f2ab504b643088f5110501b6123806c82531094211841b1bde3bfc69d8ef8824f174c8d241238a4a02f2090d1d5230a18641d0411da30a186400f825724dd046e00f8134822b10cc5f641039e3a106c79340eb8a2610dc2128f1681c3025c047850a81773e4c20d8f94814f029c71f84251f7d029e21b841b1c8d00fe3048d10803f00fc00f8c0e80871864231800f091100ee3a0827c803f0bac5da808d056a02f42f9803b09ba007c172804310964b7c09390111832029c52a825d0826040a053c4150316040a021c01f0a76137415a80bd0be60b944ee80430a6a1e0c05395510fde1fc46978ce91861029e52a8a5301133964ab0404393ba007c29d84dd056a02f41728783008628e452a8f9914a5010e0709550807f022405e80430246404401f4043807615f405e80bb0a4a029c044808d00861374175801f022a03ac0af8e0a822b023435b81730aaa341408a8de919a206c4763834306820cdc1828eab20d2089475a41158352039c0d481a1062e20dc06d8305085243ec02d8741070103ae053808d008600ec00f853f049e560455687bd0f6234b45f640e780ba43ea05dc4270075029e0448297007f010c01d801f05ca00fcac0853b01cd00fe15a808d0076010c1758bb7138200fc2108bb881371d04300408985d60c14172803b0086007c175808d014e03ac0b98555011202ec08a811b056a00ec0d4801f0d6e097c04d89f50182) (ReplayFast.packedGroup 6 0x4940948e61037a124c78b808d22f6040c2738bec837b3bec69d82431e4904a603d801f0252108c20d81fd1a7641bc11a8eda836b02f400f910d093206960d28f2308363c620d2c41f05da3c5a055d17b0155047681780bd25be01ec03a801f023a44343058499092d047605e801f18a2416408e90bc8347108c20d8f0723de3c320c2c1851e46101c7924185883e108c797417b882e10d47124163811a3d9a0aec68b06fd038e05e86710ba64d640b1862481c346ac05e403b817a17cc01d40cf986602f2059c0bd005a348409c819f222e44542eb80d6813b141c0554091817a16ac2d185b507be16c4918803f0a4a02cc04e809126ae033c3c3830905ce33b2067c0bd07a616d41ef85b10b5600fc292875b07ba1d643ab91fb05b20b7c80f90d0816702f404885a3013a075c2d583df0b6a16c401f8525012e02cc4c080e100724edc05e85ab07be16d42d8803f0a4a1d0c06784bd10c2057417d40e1817a16d41ef85b124620bac182817a812302f43c380bd012202742d583df0b6a16c42d1803f0a4a038c04b923100021d6c1ee87590eaa0c1484c80e1053a3ddc8b692ac812302f4071809d0b560f7c2da85b1007e14943ad87590072406407090990121038e05e85a3013a075c2d583df0b6a16c401f852524621d6c1ee875907a61d5c1ec9357290e038c175830d28ce0b7c80f915281c71d6c3ac83d3060e112c17390991ab2346411e8d6481c302f43aa85ab0b460f7c2da85b1007e02740eb8525246200043ad83d902a20d3c38489810d62033c66481a48123168c0eb875907be0f4c1ec830d060a02cc01c93b701220854071409d813a038405e85ab07be16d42d8803f03720eac0d4875b0eb242643a48743017a16ac1ef85b50b6200fc00081a3096a41047068185039e0dbc6c841a38b5616c42b68c0f036a0f5c11f836f164e3492070c0bd013a16ac1ef85b50b62168c01f9231034606f425e84c301c2154a0dec7590eb6426400081c9037a27da0e4c1bb0eb21d6c84c80010e9e415c4fb41bd909a19dca4c41a3817a02742d583df0b6a16c401f923100021d6c3ac83d92132068c0dd81bd00ba42543a781c9061639544fb41c98eb21d6c84c80010eaa1c4c30c848d259e41044fb41bd837604e40be884d006a30d20d1c0bd0b560f7c2da85b1007e1d643ad9099013a149400084bd03461d3c0de8c0f1a7a018432341bd837a2c8c8b49057039106f66948d7d037a415c1118d4883471cf40d141b59b3e15646dc41a38b5616c42b68c0f10c21802070c1b30345027605e85ab07be16d42d8803f00020f6404e80e1097a06d41a780270396035c0d1c56f0345072e00083d90e160d3a0dac0bd0b560f7c2da85b10b4600fc07084c3013a1494a4d83470aa6515a070c981019f30f47a880e1035a32dc11f82251a0644e4673409d817a16d41ef85b10b56168c918803f0a4a00041ee8755036a033c0b3916d0546027463741b5817a16d41ef85b10b5648c401f852500020f741ef85ab0b461d542d880cf02ce45b415190c51a0d068e39e82fa8073068c02f8039036a450c05e8ca52582025c87d8c0f232a18020dac0bd194a017c9608097034643ec8b780bd2582025c062417782ee06c20d1c0bd2582025c4c080bd2582025c175803904220ed4028805b01c9017e05e80392582025c0d1800900be016c1558bd8834702f48b28039002214f409c81a3043a1ccc05e85f30ae1068e05e85f30cea19dc2bb40c581ca260201cc0bd036a05d42f981e9034600e49608097080a32942eb81d7018a039482a90f9216a1d04a0b4175817a329401c92c1012e068417581e9034626040e580bd2582025c4c08ca5007206841758c0f034605d40b98a1914120e6c25441cb818e072c6ef41e9817a4b0404b82eb00720ed2026c04d21c506d605e92c1012e26020d1c0bd00724b0404b81a3036a45bc02981e88397072c10c41e9817a4b0404b82eb00720ed460789810396078e749855b1e11077e02991f8836b02f401c81a32582025c2eb85f3004e0aac2b786992229068e05e92c1012e329409c9420807302f43c1803882fb13341a54039817a05f405e92c1012e068c87c8039036a52ec05e92c110c246ea0dac0bd258221842148097080a095465285d7038206d41c0874f07b215442a6831f0c0e3f740eb89f30b72494c17141b58852421c1bb819d0e3e0f848a9805d195611ca0d1c0bd00724b0404b8981034603920d8cfdb0179068e05e92c1070a1d043bf8429012e09540d1850d0af6081a0d1c0bd258245cc607809722de014c0d180411d4a3aa41188ea2834706bc0cd4041833608f41118eb2807302f43bf842906a24b0404b840504aa175c0e082a71302068c020847507c241ac880854306c634d4607874d0e92075c258803903be109c0269275036a109c00c84cd0362157463286851d1e3a540118637089a1ff4367878b041e1b5475b41df84aa0a2c1578206836b014c30041b18ca6123a020c0bd034610a496080970bae16c402081ab8e92154a020c75b07b24ab495890f900820e2430c87410e6606ac245834a8357123426641a3817a10a49608097080a07040d1847521f20f643a183888347527c7ee842904aa068c3a180bd03821014843875b0b560f642a592c10bae0e24430847322da117c1518625016639dc9e98481181e)) (q (ReplayFast.packedGroup 6 0x1272053c0a7016b04a424940a7806246da050c741019d010e021811320d9010e04e8d0f08e614d419382d5014216e402193fe813b42442338b2908d2186462980da80c302d4053404f803e0bac18683050cce027429580cb009e303c123804700c203aa027c74d0cce007c33580cd0c023bac7848223045e3b5c6fa804f283903362ac8614819702740da82eb060a10bc0bc81ed02ae024c0d980ea813b1d343338277019e303c3358601034a024c0ac81b3022a3d7a049c0352ab5018612a92490cd619941de955b249e002c00481f72751011e0028471064e093c02880270576091c239804680a306cc0028471019606e41758b29023a0c9c10d84eb08e6237c01586d108da08040818061002a542402882b5203e024ca948097061a29ba049d24f2aea4e9c17183051a9d018619381030529011e193836b0aca071a002c327020606e413d82ab000a011c33d8061012602046398029051a08f476c409384e2062c14b81b901263c2c2af8f0e812719ec264847d064e072404981b304623bb42979406812701e4193827103160a5c14881030aaa06a40ed88210ffe4734121823d0abe399c76e80cd1e01018602382ab000a062c13d81b90aaa06a415f8f071e3a18a40ed881b1092113c11882430ca23ba477c91df1e3d011e13d80471e3640bc19382ab000a09dc0d34047864e0aac002827b04ee0afc13281cd064e062c08185550352496c02382eb060a245c2888fb31f5609647d840478366073413b81e100c2132423e8079052203b40dc85550352024c0b581371d363bbc786804706a6110a049c1b3064e07242d285a304e2062c14b829102063c141a4833904b60f841dc809303fe189491682c7013a242c1668f2e813b09dc03081b903b9024e049809c83c30c9c29881c8839b0c9c0e4853103160b0413b81b90aaa06a403082cb064207342a381e110421ffc226934d00463da20e6c73d03990b362708f3885970c9c0e481b324490b0631b86331ed10afe155800504f60c9c0e482bf205e0af215fc277064e15b43a08492855709ec027805300e6032e14c8492800b009c0d9827b064e040c04084c7097a06e40d482ab24b60afc06580051e11032e19381030196020215fc2bf1f8218d47e842bf8c5a18ac7e240058aaa3bac1188fc11d963f4402383530a8e076c2218821000a1ffc22642ab864e040c04084bd098e06e415582bf1f6e088c0658f88857f12f40dc80cb047a089c7be42ab897a131c0dc8f651eb208c47a480cb81960652076c327020607f429a8e15004e03b4040427b864e040c13d81fd1c2a47fa13dc02b0556192c11a827a85570c9c08188511dae0aac193810310a206e478442ab84020c9c0818851047a3c9205ecd4d24aa02dc05e40d3864e16bc98a868f09aa15ba066c28b012703340698093052d096612c934c85331d042b942958016003c040428d886a3eea12cd03103b508267ca8e27045e3dca0e3c11d038e402a0c6c327031907961f49550831b0b5419f418b843607f40878277031a0dd40dc81b30a5e062c10d81fd021e06341ba81b30a5e0c9c178811d1ece501c99e81b90206245c0eec51100a9063610d82f1023a1adc3a0828f036606341468299026a054a0c6c741051e06340d9874d04ee01847af418b80c2191a0a9d353122d043e01a907081eb0984047813281d3007c18640ab81d24e7c05540e980ea122430c92ae8163007c91c40ab80ea410400f90bc80f7043c0b58327027a15c203ac08d00de05f406d801f00ea07940da807b02ae03a203dc01f03ca0b547ad906f0d2e0a7c8e080af08c6152c2a782590792348a03ac06f0d6e062c15f406f80de01ec0818327090e02ac0ee80750926054c84f407580f601bc0818327090e082405581dd00ea47bc0d240ab85820a540dc80ab00de01ec0818327090e007c07a8493055602c47824295815601ec03a806f052a34ec735955a852b0a54160c2eb17690a56081832701560824037807b090e007c14a82c1083e0bb47cf42c19f4a106c7d0429581ea0a540578f04852b0bcc55640ab8156040c19382eb02b20b3a055c01f041201bc03d8103064e121c03a8295093202340558492841306d4081412796a6270c5de820916cd02f609380bc8243048405e403f807e02f2030c06101790af624b80bc857756b405e42b9893e02f215bc4a701790ac65ec80bc855f134c05e42ab874e02f2086c10d0179060e0c180bc854b0fb405e419f833e02f2151c47901790a6e82180bc852f47cc05e429585c202f2148c2cd017909a613480bc851f0ae405e4289909602f2140c2b7017909ee1d080bc84ef0bdc05e4271858202f2135d14d0179099e13580bc84c30a0405e425fa5be02f206ec0dd017905e60bc80bc8117022c05e425da39202f212bd10d0179094e96280bc849f210405e41dd83ba02f2124cff90179091e63c80bc84833e0405e423f9c5a02f211ad5d10179086e88a80bc843349e405e4215a4f602f2108d2a90179083e96080bc8417220c05e4207a38a02f20fed117017907ee87780bc83eb43ac05e41efa08a02f20f4c5f50179075e2fb80bc839f148c05e41cb8a3e02f20e4c60b017906f630480bc836b181c05e41a38bae02f208ec5d30179040e05e92df037201ec03a811d0206068c784412982c64dea081c0bd023a4b7c03d801f036a) (q (ReplayFast.packedGroup 6 0x63e02f8f0a82ff12a40bd8183039605fc22c8c0f1d26078c2ae902f031b46a400c417f82f6093c0eb81831d26303c2be8173147105ee0d4803f010a12a20bcc00f0a5501fe0eb95b700fe07ac008819e81230f2c048404386ea010c06d416b87220d5c27f41618a2205820b4c62119b60ee20b0c0b51a12053a0acc15902bb05743a680eb20b20d6c7af415d808e324a0acc493014e11c40028c92821709c414b40ab8156033a03ac075003e1d3413440c1801e068c060821b0215055e72e8f0d1e1609e4783403180624c9a092c125082e0622051c42d0146101c2ae8de6820b0534082820c828b01841ba81bb00ba41fa090cf430391042620f842d1c66385c1118e06820b0414084851a82170cf48c4405f811a2fb402f810b1301017e1758bed1832017c4ee83f7122e32443d78fe7024228f42878bb52b02303c19382771a5e050e15a8c1a80bf04845f6850f0346245c60c8a3d05d62ed40a18c0f10ae2ab41298c1907d6306c70d901b160e2e0c0c9805e8287048451e82eb176a30640a0d5811fce1fbc42a41218a1e081c48b82eb176a2fb44ee93eb0f621fc409083bf130104865f6810b85d62ed428780bf122e30644ee93eb0f5e3f9c0908b83042228f415a8c1b07e6042c9c84121922e143c05f89dd27d61ec43f88c1907d60a1205fc291006501362aa850f009a02f405f81b30242180205fc0bd09921d040d98600817b093c0dc8271097e12e408681ef052e1cfc323404d8a1e04740fa824f00f206e40398555011a09c405e84bf0972043424691a903de0a5c30c861f070a0134359817f059102f60d9824f038a06e403985550a1e0bac30081e30e8246a40fc845b08b202fc30087310e5218943a085ab056a0c5c782814301f6437c21480bd0fd205020a1c6010e8209c493082b7061a050624891d88243131425c84c3181e04840d981f90e86078c12785ab023a07d40e28073056a00ac11e91d9293e051c19c834918da051486e82c907c203e416289170a2208c47724121981e1d0c25c84c5036607e40f1812102b202fea4f80be8243078c92a80bf847a4762040c02b017e04740fa821b05d602340908981028206dc01f8033023a094c0404141807e047410d8033181e023417581f504a618043a18081983628f45da89dd07d200fc60785ed122e400c58393e3170630647ae87152a3e020205fc02b165211ac30c81fd070e303c01f80bf1c72330a09ec24d172205c452441378cca416a076c42b01da07b2095c07b1bf104966f084351bcd048e26b84d90c4a120c00a411f864e009c70a8080822f0c342298304822b050c1bd40ef807e0212051c407085a394a01fc03f0146475403a800f030901d601f80751a7603740518d63018b458c058c74105f502ae29a956e814700fc03a83270146097c59440a3801e07f201fc00f003e04cc03a800f0236028c01f80db003e1d341bc89811a420a1c20f826281470b5408e925880eb003c0d2800f022e124c15e803f801e007c0e483270965003e051800f039e048c01f802b08d601ae15a901e807f02c4007803f0246073c00f80a300ea2604837806a8147028c05580b1801e048c07040a3807e003a04cd059013100fe062812302d1004e009842501dd004e71384231c55003e092811f007e04540e7812320de031400f80a3001e2ab4009826c801f003c00681cf024641bc00980b08147007c0e78123023e41bc06291b7053e0c02007c123039e00240078473036a028c6808129884633da03ac1cf024601d208fc03f022a04940554115818a048c0b0403f807e048c82c81cf0c3204949ff80ab8246124a01fc01f025200fc08f82ac807f049409482a7039e18640628123003e04ac01f81c309e6045201fc1cf024a1864091803f27fe05f201fc1cf0c3e031400f812b27d2049409482a70156260409182a9007e0f94603403f864e14d401f40ab839e18640628123003e01d403782a9090604ac055862f271e11ac0534129839e04940918129023e04548378ece8253007c16e8b06824b0494335801f0252047c16e8102825304940e7861902464ffc091866901d504960918683003e03147a3863f0246073c09480c5003e0c02081c2ad160d031609b8103024a048c075874d248606ec06241378206049408ac123014d040e09181cf003e040c092807b024a048c0e79249003e040c089cdf9084a3c92081d1c10c3613b430c8fff20de49642448d0f064e14d401f81c107920f6c14e958481db10ac0c79088819b36f485d40b582f63e8c21b8e2a8027004c0468f67230a02340098c6101d9004e0468f672512004c1ba80610e821214921828e8027004c29540a78a2e105c21b8f1a80f7105c29b4013811a4a1c0538697003e005c0da80b502ba00fc06680130226150423981bd00f6152c0814113814e1a5c00b80b508e602340de807b031a5504081d17b02f902d60538473011a06f403d934f0169004e0da801302824c3c01f40cd88e6023405381bd00f603349a780eda2f6124a066c473011a029c0de807b036a1a5c00f8017250e057401f813d019a1504076854b0c7205f2076d3ff01d50336239808d014e06f403d8697002e06342b995410e8205f203dc697003e005c35b820f1ece4614242848902ba0634004805d0ac2523c0dd83b100f5029e046801f1ece3bcc05340cb8786) (ReplayFast.packedGroup 6 0xd2002c00900ea001433486a70131001603a80c3009a00240e58471010e014ca1381b9000a46546a782931e86093a043c0750012072c1ba40758136013400484b7023a072c06480b708b613c403a91951d9d01d619392e908fe19843eb404d809a022ca0c800900ea026c0438db48147047431286a72b71022e026800900ea026c04381cb049233346da404d801201d40269601011502660e5810a811700240e5806b023a1894322812080d7047403540758396047433484b70c7e1894035c4d71faa1cfc14d404d8012072c035801f00ea030c0268e8d09720a0203ac271056d0136035806f003e00240e580c30a521a9c33b8e3704e20132035c009039601ac02984b900ea544a035c00903960dd4043845b08ba38dc8e593a3049101360e582b700a612e40459512802318949308204801300fc0268011001254f40534051800a0212026c0110012416402891d5254a49dc6078125009a157421a84171c89014601f801100120144035815906e901ae01f805100d619bc008800905d60262028c085023e014204cd059044200fc05a8457014632fc04c825509fa22c2051c0b5007e0302035c01100124614053401180124164acc902f0cd21a0c31f801102ba00d63a6814a80230024684810a801335cc01f8011006a19bc065800900d6028c08e850922ae017406991c68147026c23991d320b2351c8e38327023a09dc2dc406b8c96493c8e58d7e8013471c193809b20b200241ae84511a350026af284eb22ae00248e3809b20b2351c157806b08d900d6008809b20b2028c05c8035254a49dc607804d082e0cbc11382331c1d00d682c809b1a8e27dc27c84f709d647ec0fb8449022e453c41a861907960abc01a846c8173028c2758011000208d43258037040a4984312867301720c9c15790b5267502e6175868920b2045c1e881b508c9028e00880a30172192c8e582488173026c82c814d0246047410d40a381364164666814d0d2e005c7ff8407085a317405d80b90d124a9408280a3122502e6216809b080e317405d8fff09de04742b080b881770e4c93b40b9885a101c62e811d0146303c1938c968023026c82c82ff00221a5c27b84ef1ffe190c00b80f5006e081492786a7055e19cc05c80bb24ee303c05180bc81eb416404d8e01029a371c08889168023026c82c801101ea245c03481271c02357c05d8e08824f416404d84511c6d048e95292770146303a07ac09b20b238dc22880f5249613ac04d905905fe04746a3829f0246223c16e832720ea16e42368563109e545a091ce0105de245a07ad0590136186432591191c020b7417584568023004430d866f056a1b22008d157001200448e3832720b2026c17f846d02464d1c83a40cb8c861462060c4ff122d02f67c5822b056502ee05c8407048a0aca05cc0bb0171026e029808390a212e4015806f010501862658060812f523c8bb4081835a3a4203cc74104fe006203ac37500e706cc023406f85d6007c007806f007e09840c7813301ea01d41ba80db0de2016400a807301820ec41d5874300f208a40c0828e80f3003c037807506ea063c1d8949f007e007c09980db00b20eac1fc808d04c21bc403980c105d62edc7008d5f024d01ce01f801f001e01d403780f50266036c02c904c809b06242ae8e531f2208947b6404b864e09dc6424047810201e4037804721ce1d0415c82fa808f0204039809b0096011c825806f181e072c0268cc28097026c38a81b900de0bac025803302a2025c3999285061a06546a7404b856a0234037804b122e2fb405e943d0f5e1ec444087f10196031617c80c481970bac5138d13178d03161f481e528a6295205ec2eb138627bc4f88495133d026e0378081057206e43a7925b181e180404d84bd232a017c190409b897a02f2040c08108e200148ea408180de02042958047181e026c03780810a56011c607860100de02042958047181e06f40da8473092607e409484eb0b72119497b4081835203143a080810925031615182fa809701bc02581d7049e082c42783328097082c0eb81ed0786012c0d1809726ad012e04681d7109e084417581a901960c149708917072203142aa804a818b082c0c8913103ae213c0f682110189032e01393d10415031606280ca809700140258439101a418c0ed404b8096012475740cba5c20bac18281b901960d540a383c3027e424c9438f6724b655a20a3c1471a9d032e97082eb060a06e40658a6e833f017c0c9c11d0391044e03d8112831f007c134803e82ff064c254817b0352009c0bf818f0aaa078c34c818c831f3a4c0c784c7097a3c3478480490caa069a0c7c277181e0c9c2b7805322dd05fe0c9817f095205ec0d4818f004e131c2618f070a8e3c4c884925b0c8d064e0c9817f095205ec007807104ee067c193821b0ade0a2481785a30b4a11f425c8157801e007c07f81a91dee3c340b381571c3a497c293419f801e12a40bd818d181d064e0bd84a905aa064c00781fd031a3a4c13581e900e207d407f854302fe0bac0cf81a5036e3c248ca8385027906de00c80490cbe069e222880d20c607420d2cf0b20963c24024852d1e22437c7878bed06ce27ac2728a4b1c25063674981e30aba40bc2ba818c833f3a4c00781fd04e20b54607904f03c6157410b81e6832705fc254817b031e12f40f182bb181d)))) (q (q (ReplayFast.packedGroup 6 0x59a018c035056a00c40378981007e0bac191840304ce2ed44ee8b831686301a018c03f001e37fc01b932900ee00c201ac00f040d008e00785148037009401f800f003e01340b7801b099206bc0bf84511fa63b6200dc01b009a01240b78025006a00fc00781af0ab605fc6fb8439098a491c4048f191db21ffc31b8023089a151c3a58f34809b003c74c800f006a37dc01f807700de003c0268267040e035a026c03f00ee01c4037800f21f60c9c144819d015500d601a800f1d32018c01ec00f003e00ee0998d21026900d60d6802580de260200dc00f1e45004e7978f1b09c63992008c1b9010900360068025054900260e084f9043210042328274800b06a407740018076004400280090396036c030863d05d6047433f80010026028c3a0874d04363d7c00c8c0f2302144413f401381b601840748d4d0069000600480010306303a000c00505d6002400881cb01b6018401d874d0cfe03fc22e800120ae4eac02d83f92676484c00980e909fe01d4768823b015a02940cb90e2802700240e5801100b60fe400280db0cfe4eac01d909924c2006c75386f68003001400082eb001200440e580db00c200ec3a69099002605b401e926101f60b0c02684f50afa2602026c0db00c2021c0458657293d00f607484ff1a9a021a01dc009002200140e5806108ba036c48b90990eb6135c01d803d023a0c9c14c88df043e016c0f88014807b00ec00880050012072c48b800101ba036c3a0951905f500ee00880050012072c03080db0c7a245c33f803b1a9a007c01a403b8186028a009c25d001300fc48b8001130214740048011023a086c27b815902c1002600880090e820014009804d00c1004e002801100121d0406785b1064e0bac0348c3b002603a427f8115029d004e002801100121d04067853d0b62091c1938069000230ec009917f26f9004e193811480130044002807b007601a4002800100220bac00980db02fa13dc27c8009007a13ac62e8c5b055e013e6078427130100260be803f01d2002201ec17d01b608d401f914f07fe059a01dc03f122d004e01f82eb00220014027803b02fa13dc27c8013046a00f418280e9093600e201ec04f0022001401d817d09f213dc01f82eb0011004e0278011000a00ec0be84f909ee00fc175809300130024009403b809e00bc01f82eb00220004002811d0e82038402b803b181e024c035866b012a115c01e814f1b7a13e4275815f240e00d204ac2dd0152034401e4093860a03a40af803880af0bac02b8fdd01d1015e008804f000a015c035c6830c7a03aa02bc66b02aa19ac11a8034809f0044002806101b6024c008800501b6018431e86830cd60bac01d804f060a03a40af8174809f0044002803f01a213a2026c247019e55943fd403783ae03b200dc1cb00220014161821324c2189422d8060802300dc0028011000203bc00d804d099211644c08c0f0afa301a026c0111ac600140588011864e000400840378002006c08e81f48037003c0e580848023093c0774001800a013402781cb0002132403590988003013c0e58005012a01343258d4d009e00040e5867f01450006027825d0002013c0e58005009a192c03980db006e03ec0084001809a3534141864b2396015ca4f804f0396000403780050332006ca33944328d20b7c06d928f01a2022a00dc04d0c96472c02781cb000a006c04ac07301b5006e21883d1009a0004a4f8d4d0332015c18c8037009e072c03781a9000a1314068808b246a0dac16e8c0f23d60ec4104807500363e741178f7881170a6460789690079015e0278459009a3534a4f80370c9604740e581f5000201bc00290cb01f2066412a807301b6015c04580952302026c16b80118cfe004204dc06f017e0ec417a880718864dd4623409584aa047428482a10b6e0b14604408b809e072c0268d4d00e6001406d867f0d4d013e026806f000a022c8fe95f302fa18fc8e1868302aa013c0be408b809a57cc026800501160254039817d0c7e470c341804f05b9025600280e100e605f2045c06f05d60c1422b8073029d0136039804c810f3b4418a823b1c4e156c6ee40759c4e1564717404d809a001403a80610c7a1d04043845d02da01bc05f825d0cfe42648dd808b016a026c09b80e3012a4cbc05d91371a7a02e204ac06f017e479405b80952a520fe205dc06f05d6030205ccc0f009a021c84c91bb0116001403c40b580de0bac10f8457275600f4607409b81160014030863d0c0648f4280806f02a5022e175830501d20b0c9304087809a001403a80610c7a1a0c335874d02121a5203ac04d000a072c075874d039618f4341866b009e052a020c19b008208f411881d91e91010603a80410446156c7c440759eca156c754404d800a01cc03780db0396245c034812a801305ac48b4005801201340028075010e026c04586771d9d02661f590248117026403782eb0012021c22d809b000a01d402681cb023a189405184d7011614240c5919481330024043845b08b2026c0028075009a072c04c80a3016a093c08d810d011502d610a824f064e523c24640998012001403a8087013619dc0268ece810f002400281cb04e207ba03ac4b7049607ba002c00900ea013400282eb010d022e07480c11c01021e074824f021a42f203ac2eb0012001402680e900ea04341274075a05e) (q (ReplayFast.packedGroup 6 0x72412781c30226124c275802b0b7256dc03f856503d500d6000898102f2007412b809d028900ce0468089183100c600180010a1e067a008c9dd028600c451e808d05d600cc0b78011176a30641c580f08067023409794848063050c4ee8a3d05d62ed40468c1907ce260200fc001003d00a6000811d039211cc08980a70ac64932013c0010026009c20684110a663fac2208b1e804f004c9f989f0804b004c00180671be238e40bd40238f6e00e2010c68f0d91007e344927703d500760c380108037068c434400d81ee003200cc09119fd001e175800680030bac0018917176a02340018327000200cc0eb81e913ba306467487f10189004602381ba80030c9c0eb801901ce0064000801b003a007c0da800f1896004200fc3270b3a169c2ba81aa803b000c00d8019064e00748ea8575097a009c18f401d8032260419381d701ce039200dc00100322604193859d0b4e19a48179599096e12342a9805d0e960392000c0190002009c00f4001803a006c0008019064e00841c6948f091a412c33f874e8043007400d800100320434193800f291e0d0c246867f1d9d00060da81d7064e00640a493e71302056c00f80e50b4e1d0c3a6938d0001007e00180de8037000c00e8019021a260419381d7003605241a393e701ca47548178575097a014c8d49373070a017c09e8e988037007400c8981064e303c0eb801b003e0d1c072401f821a0c9c8ea902f097a1d240c6834d09f5007600e8019064e4ac424686210c320234389401d80320c9c0eb92b121f6123482584870c4219fc3a781b5000300040084019836a000c00e8019064e303c00f860119861d0c3a0805f099246f422d800301b60c9c6078cc300be01f4884948f1fba0814020401f80320c9c60786010e82061200ec019064e303c0da80030b4e1804661873d0e82017ca378184803736f406b4019864e075c00d8019003a0c9c0eb8dbd036a1f1c06d832703ae06842d387410e8e4a8c000401d80060c9c0eb8dbd019a03acaad811280330c9c02781d7064e358c001816d00be0c9c0eb81a1130200640da93348033000c0b6805f06e20c9c60780190ab206d4791401b8006526c20c40118006017c008804b0036007c510801d181d007e0018011001e132418f810d00524daa00ec7430a41006e001805f06ea036c0868451029900461d581b907620dd406d9041293e3b3a007c011001e1d3408940118006004200bc3910027000c48b400f80261d3400b8485001e18840004017a3aa004e0098003064e05a4000852a80270c9c0c980030e9a11c40288042801f000c295804280070bac0468003006201bc00d89808007003c193828903fa00c4037801f0026000c1af8132800700fc0078277000612fc0504003807e004c001818302c6433400781fd00620c9c144806f003e42f439f835f0261004e01f8013007a003c03b806f064e0a240fe80d6802700fc0078277056211fc0fe80030436489439e82f103061adc12a81630b4601bc4c083270512007c34b8017021e059c3db843d07fe059483587430e8255d410e873f02ae2fb402a82430025000e0018021001e009401b8023035a031c00e80db248e08dc747401d806e009401181ad004200d474e801d1d2a00fc25b82451d35008e00f800f000604d40128037005a04cc0478031007e01bc6eb81af1be2008c02c80fd002a04ec01d8327030607f414480d502ce0d0c8f2403b80b200c48c4904b19ea04f2011c003004a00dc6eb81af004637c201bc01f001e000c01d4035803e003c0018135026637dc01281ad1a423a62001c03f001e09dc018806f05d602344c08003097e1d04067801b947a2ed460c8141181d000e00d806f007e2604046800f056a0bac01b80ff006a12e4026821b00063c947408045176a306c60c8c0f0a5a0e7c04c4003804200dc01f8035001e013410d80710092137c00f81310472000c6a6949f24aa02bc230404d807e01c401a93770092137c037800f056a007c01b813100ee168c0d182d503f6495430c901f009a387492f91e50205013616a81a302cd00d600d8049007e003c264804d043600d479c84e11e3501360378981011a0ad417580370062007c8ca81df05ba0ab45748b1b06fa28f458e839f025900d6007803f0992006c02484df00de007c01b813100e200842d185a503460b5401a822d1de2059c70e867724bd00d616a81a30b4a168c26f806f1302023417584e1006a08b477486772082497c1d28101073e3c1a00dc03f003e003c01b8131004201bc00d84bf1e5e08b477691952082086c059852e809300fc00f800f006e04c4010827117da060c14b80c3056e1314556800304de08e479c4037801e04641248bed011a003c15a803f05d6046401082030972131400d8037009a1954018803f01fe074c51e8bb51836306402482430259013679384e51cc100de00782491cca3cbc3658f388043003c01f801f01fe3bf478080371dfe013426284bf1df2138431980571cf6046472d8021088e20043f381d480af007c77d800f1dfa00fc07f80790981013600f800f026604d46f780251a42020201bc01f007e01bc007867b006e04cc09a8def011e1bc44c08fed010100de00f8f01001e3bf4138803f00e200dc77d80831df20a5c2af4037803e3c040078efd01fe07cc73d811904921b2c72d403580de) (ReplayFast.packedGroup 4 0x8a005c01303460704003802f0012002c20281b1027205dc007805b1302144404f828b2375003e02d803100321d343a1817d001e091c8a091ba801f00040d0883706d20d8c958854b00d9002e02e800b027205da005c013000201740d181c9001205e425a802f000e00c400c800f0e92002c87d80130002000c00381c1034608fc2b191490035002e0098001000601740d181c902f212ec003800b223e4edc94291fb2179003e00080130006023400486b700ba42540d181c902f212ec003802f056a0704018801905d61d3c09c90fb08fa158c2dc90390042003c01680e91b89003e00980010006068c0e48007002a426c87494990035002600980010346072400380310032093c0048981001e0044053924301d500460098003000e003485d400f8026019c0078007004a03bc139400585d62ed44ee80130066004417585030002004c002824f0062023415a801d048203649078bec803b009c5f64005801e00144c080730002007400f81c30062006401a811301d6047408a81c8800b004c000800f038600c400c81a900ce00dc0bc802b056a00146f8842707ca0e541398c0f265200a413e8b8e8067004c1758503006500de00980010006019c12b80971bed00ce4ee82eb00662ed2015c001049e1d040158cbb0ad500ae0018001023a))) (q (ReplayFast.packedGroup 3 0x14005800d0e861ce417d400d80260014001800b000e260401782eb001a289450e839502fd00360098005000e2604005800305d6003c749800d072d003e0098003000e26040b88b82801b0e7c74940038002000c009800b000e00244c081a3039205e401782b500620064006800f01f200548b5837d102239d200ac0010026068c15a803100320724017800902f2001c4c0800b001a003c17584bd01ca0e9400b8305211a03ca006c2eb001a12f4008400d811a1adc8b58c0f0c021c54006810702e60942006cf270ab63a72005c0030026001c005800d242d002e009800713020bac0058011800606fc009400f8382) (q (ReplayFast.packedGroup 1 0x240bc89810016003425e80e50002004c00380091302002c0d181c902f212f4001802f05d6003c23f8c850a7a05dc008400f802604f40328dd6801b) (ReplayFast.packedGroup 0 0x13000200140d180070392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36747 : (runProg 6 (evenMask 217) (s36747,get4 s36747 0) p36747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h74 h80 h84 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u20 := (R (R (R (R (R Z5393 u39 39) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s36747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5227 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1532 93),Z5816,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2440 44),Z6794,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5450 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1801,Z6078,Z1801,Z1801⟩,⟨(R u124 Z2668 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z4858,Z354,Z354⟩,⟨Z1241,(R (R Z5559 u39 39) u103 103),Z1241,Z1241⟩,⟨Z1969,(R (R Z6326 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u124 Z2983 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z542,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z542,Z542⟩,⟨Z1408,(R (R Z5682 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z6518,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7582,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z5257,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1569 29),Z5841,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6816,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z4751,Z261,Z261⟩,⟨Z1145,Z5475,Z1145,Z1145⟩,⟨(R u44 Z1829 44),Z6128,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2757 u56 56),(R (R Z7305 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z389,Z4896,Z389,Z389⟩,⟨(R u93 Z1299 93),Z5587,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2069,Z6364,Z2069,Z2069⟩,⟨(R Z3023 u60 60),(R (R Z7451 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z561,Z5071,Z561,Z561⟩,⟨Z1440,(R (R Z5713 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7644,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1006 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5976,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z4802,Z288,Z288⟩,⟨Z1180,(R (R Z5505 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1856,Z6246,Z1856,Z1856⟩,⟨Z2805,Z7344,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z4953,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1345 74),(R (R Z5609 u39 39) u103 103),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2133 u97 97),Z6414,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7486 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5140 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5737,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7735,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨(R Z1091 u81 81),(R (R Z5427 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1753,Z6014,Z1753,Z1753⟩,⟨(R u49 Z2590 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4830 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1199,Z5533,Z1199,Z1199⟩,⟨Z1936,(R (R Z6295 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2939 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z505 74),Z4992,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1388,(R (R Z5649 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2229,Z6464,Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z7522,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5171 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6769,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z5235,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1536 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u128 Z2475 128),Z6800,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1132,Z5458,Z1132,Z1132⟩,⟨(R (R Z1814 u97 97) u103 103),Z6092,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),Z7089,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z4866,Z360,Z360⟩,⟨(R Z1251 u120 120),(R (R Z5564 u39 39) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1974,(R (R Z6334 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u124 Z2987 124),(R (R Z7435 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,Z5041,Z546,Z546⟩,⟨Z1412,Z5687,Z1412,Z1412⟩,⟨(R u44 Z2257 44),Z6526,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7599,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z5266,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1590 93),Z5852,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6821,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z269,(R (R Z4764 u56 56) u120 120),Z269,Z269⟩,⟨Z1151,(R (R Z5481 u39 39) u103 103),Z1151,Z1151⟩,⟨(R u44 Z1833 44),Z6148,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2777,Z7314,Z2777,Z2777⟩⟩,⟨⟨Z398,Z4906,Z398,Z398⟩,⟨Z1316,Z5593,Z1316,Z1316⟩,⟨(R Z2078 u103 103),Z6380,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3029 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,(R (R Z5098 u56 56) u120 120),Z565,Z565⟩,⟨(R u124 Z1446 124),(R (R Z5721 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7658,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1011 20),(R (R Z5299 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u128 Z1650 128),Z5984,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z4811,Z292,Z292⟩,⟨Z1184,(R (R Z5513 u39 39) u103 103),Z1184,Z1184⟩,⟨(R Z1865 u108 108),Z6256,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7362,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z4969,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1350 74),(R (R Z5617 u39 39) u103 103),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2161 u10 10),Z6428,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7492,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z671,(R (R Z5149 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5752,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6720,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,Z7754,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3855,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1102,Z5434,Z1102,Z1102⟩,⟨(R Z1760 u97 97),Z6022,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4839,Z331,Z331⟩,⟨Z1203,(R (R Z5538 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1948,(R (R Z6302 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2953,(R (R Z7413 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z5004 u39 39) u103 103),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,⟨(R u128 Z3198 128),Z7552,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z771 u80 80),Z5177,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),Z5788,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6774,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5240,Z979,Z979⟩,⟨(R u29 Z1555 29),(R (R Z5826 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6806,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,Z5464,Z1136,Z1136⟩,⟨Z1819,(R (R Z6110 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,(R (R Z4876 u39 39) u103 103),Z369,Z369⟩,⟨(R u29 Z1255 29),Z5570,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R (R Z6344 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2991,(R (R Z7440 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z551,(R (R Z5053 u56 56) u120 120),Z551,Z551⟩,⟨Z1416,(R (R Z5694 u56 56) u120 120),Z1416,Z1416⟩,⟨(R (R u44 Z2266 44) u60 60),Z6548,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3324,Z7621,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R (R Z5277 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1594 93),(R (R Z5871 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6829,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z4774,Z277,Z277⟩,⟨Z1164,(R (R Z5487 u39 39) u103 103),Z1164,Z1164⟩,⟨Z1837,Z6162,Z1837,Z1837⟩,⟨(R Z2781 u120 120),Z7321,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4913 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1330 u10 10),Z5599,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2082 u120 120),Z6392,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3034 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5107 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 Z1455 124),(R (R Z5726 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),Z6658,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7673,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1051 29),Z5306,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1733 u33 33),Z5992,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2576 49),Z6871,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z4815,Z296,Z296⟩,⟨Z1191,Z5521,Z1191,Z1191⟩,⟨(R Z1870 u108 108),Z6276,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7399 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4973,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1360,(R (R Z5626 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u74 Z2182 74),Z6440,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7501,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),Z5158,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6735,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3521,Z7784,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1111,(R (R Z5439 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6984,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4847,Z343,Z343⟩,⟨Z1209,(R (R Z5543 u39 39) u103 103),Z1209,Z1209⟩,⟨Z1957,(R (R Z6308 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2967 u60 60),(R (R Z7418 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z518,(R (R Z5013 u39 39) u103 103),Z518,Z518⟩,⟨Z1396,(R (R Z5668 u56 56) u120 120),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6488,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3234 u64 64),Z7568,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,(R (R Z5189 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1507 29),(R (R Z5795 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5247,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4744,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R (R Z5469 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u44 Z1823 44),Z6120,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2742,(R (R Z7299 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z380,(R (R Z4881 u39 39) u103 103),Z380,Z380⟩,⟨(R u93 Z1286 93),Z5576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6356,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3012,(R (R Z7445 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z557,Z5064,Z557,Z557⟩,⟨(R u20 Z1424 20),Z5707,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2303 45),Z6564,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u20 Z1002 20),(R (R Z5285 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1627 u16 16),Z5968,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),Z6834,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,Z4782,Z284,Z284⟩,⟨Z1172,Z5493,Z1172,Z1172⟩,⟨Z1848,Z6238,Z1848,Z1848⟩,⟨Z2785,Z7332,Z2785,Z2785⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4919,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1341 74),Z5603,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 Z2116 109),Z6404,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3044,(R (R Z7474 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z605 74),Z5120,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 Z1470 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6668,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7702,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z5418,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R u49 Z2586 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R (R Z4822 u56 56) u120 120),Z300,Z300⟩,⟨Z1195,(R (R Z5528 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z6286,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4983 u39 39) u103 103),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1376,(R (R Z5634 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z6452,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7513,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5165 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1495 93),Z5768,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6765,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3536⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,⟨Z1119,Z5445,Z1119,Z1119⟩,⟨(R Z1789 u33 33),Z6056,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2626,(R (R Z7069 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4851 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1218 20),(R (R Z5551 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1963,(R (R Z6315 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u124 Z2973 124),(R (R Z7424 u16 16) u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z531,Z5027,Z531,Z531⟩,⟨Z1403,(R (R Z5676 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u44 Z2243 44),Z6500,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3263,Z7576,Z3263,Z3263⟩⟩,⟨⟨Z901,(R (R Z5214 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1527 93),Z5801,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5229,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 Z2446 44),Z6795,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,Z5453,Z1127,Z1127⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7078 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z356,(R (R Z4860 u39 39) u103 103),Z356,Z356⟩,⟨(R Z1248 u84 84),(R (R Z5560 u39 39) u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1971,(R (R Z6328 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u124 Z2984 124),(R (R Z7430 u16 16) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z543,(R (R Z5034 u39 39) u103 103),Z543,Z543⟩,⟨Z1409,(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),Z1409,Z1409⟩,⟨(R u44 Z2251 44),Z6520,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7583,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z5259,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1580 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z6818,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z4757,Z262,Z262⟩,⟨Z1146,(R (R Z5477 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1830,Z6132,Z1830,Z1830⟩,⟨Z2768,Z7307,Z2768,Z2768⟩⟩,⟨⟨Z391,(R (R Z4899 u56 56) u120 120),Z391,Z391⟩,⟨(R Z1304 u81 81),Z5588,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2071,Z6366,Z2071,Z2071⟩,⟨(R Z3024 u60 60),(R (R Z7453 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z562,Z5089,Z562,Z562⟩,⟨Z1442,Z5715,Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,Z7646,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1007 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5978,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6843,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,(R (R Z4805 u39 39) u103 103),Z289,Z289⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨Z1857,Z6248,Z1857,Z1857⟩,⟨(R (R Z2810 u39 39) u56 56),Z7345,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z486 74),Z4957,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1347 74),Z5610,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7489,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5144 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7736,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨Z1095,Z5430,Z1095,Z1095⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4834 u56 56) u120 120),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1200,(R (R Z5534 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1937,(R (R Z6296 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2942,(R (R Z7409 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4994 u39 39) u103 103),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1389,(R (R Z5655 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2230,Z6470,Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z7525,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,Z5172,Z750,Z750⟩,⟨Z1500,Z5777,Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6770,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5237,Z936,Z936⟩,⟨Z1552,(R (R Z5822 u39 39) u103 103),Z1552,Z1552⟩,⟨(R (R Z2483 u80 80) u108 108),Z6801,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R (R Z5460 u56 56) u120 120),Z1133,Z1133⟩,⟨(R Z1815 u97 97),Z6094,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2713 113),Z7101,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R (R Z4868 u39 39) u103 103),Z363,Z363⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5565 u39 39) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1975,(R (R Z6336 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u124 Z2988 124),(R (R Z7436 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z547,(R (R Z5043 u56 56) u120 120),Z547,Z547⟩,⟨Z1413,(R (R Z5689 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2260 44),Z6528,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z5267,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1591 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z4769,Z270,Z270⟩,⟨Z1154,(R (R Z5482 u39 39) u103 103),Z1154,Z1154⟩,⟨Z1834,Z6154,Z1834,Z1834⟩,⟨Z2778,Z7315,Z2778,Z2778⟩⟩,⟨⟨(R Z400 u80 80),Z4909,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1322,(R (R Z5594 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R Z2079 u103 103) u120 120),Z6384,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z573,Z5100,Z573,Z573⟩,⟨(R u124 Z1449 124),Z5723,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,Z7661,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5302,Z1042,Z1042⟩,⟨(R Z1653 u80 80),Z5986,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z4812,Z293,Z293⟩,⟨Z1186,(R (R Z5517 u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z1866 u108 108),Z6260,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),Z7364,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u74 Z492 74),Z4970,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1352 74),(R (R Z5621 u56 56) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2171 74),Z6432,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u124 Z3093 124),Z7495,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R (R Z5153 u56 56) u120 120),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6725,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3501,Z7770,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3857,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1105,(R (R Z5435 u39 39) u103 103),Z1105,Z1105⟩,⟨(R Z1761 u97 97),Z6024,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2605 113),Z6965,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,(R (R Z4841 u39 39) u103 103),Z332,Z332⟩,⟨Z1204,Z5540,Z1204,Z1204⟩,⟨Z1951,(R (R Z6303 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2963,(R (R Z7414 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R u74 Z510 74),Z5005,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨Z2235,Z6480,Z2235,Z2235⟩,⟨(R u128 Z3199 128),Z7554,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5179 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R Z5243 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1556 29),(R (R Z5827 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z6807,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4741,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,(R (R Z5465 u39 39) u103 103),Z1137,Z1137⟩,⟨(R u44 Z1820 44),(R (R Z6112 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2726 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,(R (R Z4877 u39 39) u103 103),Z372,Z372⟩,⟨(R u29 Z1260 29),Z5571,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2043,Z6350,Z2043,Z2043⟩,⟨Z2997,(R (R Z7441 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z554,Z5056,Z554,Z554⟩,⟨(R u20 Z1418 20),Z5697,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6552,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3325,Z7633,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3761,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u20 Z999 20),Z5278,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1595 93),Z5956,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z6830,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,(R (R Z4776 u39 39) u103 103),Z281,Z281⟩,⟨Z1167,Z5488,Z1167,Z1167⟩,⟨(R u44 Z1838 44),Z6164,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2782 u120 120),Z7326,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4914,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1333 u10 10),(R (R Z5600 u39 39) u103 103),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u124 Z3035 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z5111 u56 56) u120 120),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u124 Z1458 124),(R (R Z5727 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2324 109),Z6660,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7675,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1065 u17 17),(R (R Z5308 u56 56) u120 120),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1734 u33 33),Z5994,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2577 49),Z6872,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z297,Z4817,Z297,Z297⟩,⟨Z1192,(R (R Z5524 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨(R Z2839 u103 103),(R (R Z7400 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4975 u56 56) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1368,(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6442,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7506,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z5161 u56 56) u120 120),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6737,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R (R Z1786 u33 33) u39 39),Z6048,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),Z7011,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z4848,Z347,Z347⟩,⟨(R u20 Z1212 20),Z5545,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1960,(R (R Z6310 u16 16) u80 80),Z1960,Z1960⟩,⟨(R Z2969 u60 60),(R (R Z7419 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z519,(R (R Z5017 u56 56) u120 120),Z519,Z519⟩,⟨Z1400,Z5671,Z1400,Z1400⟩,⟨(R Z2239 u108 108),Z6494,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3235 u64 64),Z7569,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,Z5192,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5796,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z5248,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u29 Z1566 29),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z4745,Z244,Z244⟩,⟨Z1142,Z5471,Z1142,Z1142⟩,⟨Z1824,Z6122,Z1824,Z1824⟩,⟨Z2743,(R (R Z7301 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z382,(R (R Z4882 u39 39) u103 103),Z382,Z382⟩,⟨(R u93 Z1287 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6358,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3016,(R (R Z7447 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z558,(R (R Z5065 u39 39) u103 103),Z558,Z558⟩,⟨Z1425,(R (R Z5709 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6572,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,Z7638,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1003 20),(R (R Z5286 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1628 u64 64),(R (R Z5970 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),Z6836,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨Z1175,(R (R Z5495 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1850,Z6240,Z1850,Z1850⟩,⟨(R Z2786 u120 120),Z7334,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4920,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1342,(R (R Z5604 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6406,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3051,(R (R Z7477 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5123 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5732,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6676,Z2329,Z2329⟩,⟨Z3460,Z7706,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z5420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z4824,Z302,Z302⟩,⟨Z1196,Z5530,Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z6288,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4987 u56 56) u120 120),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1380,Z5637,Z1380,Z1380⟩,⟨(R u44 Z2198 44),Z6456,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7516,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5166 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6766,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3540⟩⟩,⟨⟨⟨Z185,Z3877,Z185,Z185⟩,⟨Z1120,(R (R Z5446 u39 39) u103 103),Z1120,Z1120⟩,⟨(R (R Z1791 u33 33) u39 39),Z6058,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2628,(R (R Z7070 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z351 u103 103),Z4852,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1229,Z5552,Z1229,Z1229⟩,⟨Z1964,(R (R Z6316 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u124 Z2975 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z536,Z5028,Z536,Z536⟩,⟨Z1404,Z5678,Z1404,Z1404⟩,⟨(R u44 Z2244 44),Z6510,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7578,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5218 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1528 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5231 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5818 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6796,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R (R Z5456 u39 39) u103 103),Z1128,Z1128⟩,⟨(R (R Z1812 u97 97) u103 103),Z6084,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2681,(R (R Z7080 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z357,Z4861,Z357,Z357⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5561 u39 39) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1972,(R (R Z6330 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u124 Z2985 124),(R (R Z7432 u16 16) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z544,(R (R Z5035 u39 39) u103 103),Z544,Z544⟩,⟨Z1410,(R (R Z5685 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z6522,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7585,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R (R Z5260 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1581 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6819,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z263,(R (R Z4760 u39 39) u103 103),Z263,Z263⟩,⟨Z1147,Z5479,Z1147,Z1147⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨Z2769,Z7309,Z2769,Z2769⟩⟩,⟨⟨Z392,(R (R Z4900 u56 56) u120 120),Z392,Z392⟩,⟨Z1307,(R (R Z5590 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2074,Z6368,Z2074,Z2074⟩,⟨(R u124 Z3026 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,Z5091,Z563,Z563⟩,⟨(R u124 Z1443 124),(R (R Z5717 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3390,Z7652,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1008 20),Z5296,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u128 Z1641 128),Z5980,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2555 113),Z6846,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z4806,Z290,Z290⟩,⟨Z1182,Z5509,Z1182,Z1182⟩,⟨Z1860,Z6250,Z1860,Z1860⟩,⟨Z2828,Z7347,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4958 u39 39) u103 103),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1348,Z5611,Z1348,Z1348⟩,⟨(R u44 Z2139 44),Z6420,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3087 124),Z7490,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5146,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7738,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3852,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1099,Z5432,Z1099,Z1099⟩,⟨Z1756,Z6018,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z4837,Z328,Z328⟩,⟨Z1201,Z5535,Z1201,Z1201⟩,⟨Z1940,(R (R Z6298 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2946,(R (R Z7411 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4998 u56 56) u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1390,Z5656,Z1390,Z1390⟩,⟨Z2231,Z6472,Z2231,Z2231⟩,⟨Z3183,Z7533,Z3183,Z3183⟩⟩,⟨⟨Z767,(R (R Z5174 u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1501 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6771,Z2382,Z2382⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z941 20),Z5238,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1553,(R (R Z5823 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6803,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1134,Z5462,Z1134,Z1134⟩,⟨(R (R Z1817 u97 97) u103 103),Z6096,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),Z7120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4869,Z365,Z365⟩,⟨(R (R Z1253 u84 84) u120 120),Z5566,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1976,(R (R Z6340 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2989,(R (R Z7438 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z548,Z5046,Z548,Z548⟩,⟨Z1414,Z5691,Z1414,Z1414⟩,⟨(R (R u44 Z2263 44) u60 60),Z6536,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3756,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 Z996 20),(R (R Z5269 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1592 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z4770,Z275,Z275⟩,⟨Z1155,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z1155,Z1155⟩,⟨(R u44 Z1835 44),Z6156,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2779,Z7318,Z2779,Z2779⟩⟩,⟨⟨(R Z401 u80 80),Z4911,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1328 u10 10),Z5597,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6386,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3032 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u44 Z574 44),Z5101,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1451,Z5724,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3430,Z7662,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨Z2574,Z6857,Z2574,Z2574⟩⟩,⟨⟨Z294,Z4813,Z294,Z294⟩,⟨Z1187,Z5519,Z1187,Z1187⟩,⟨(R Z1868 u108 108),Z6270,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7375,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4971 u39 39) u103 103),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1353 74),Z5623,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),Z6434,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7496,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z5156,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,Z7774,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1107,Z5436,Z1107,Z1107⟩,⟨(R Z1762 u97 97),(R (R Z6042 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2612 113),Z6971,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z4842,Z334,Z334⟩,⟨(R u20 Z1206 20),Z5541,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1954,(R (R Z6304 u16 16) u80 80),Z1954,Z1954⟩,⟨Z2964,(R (R Z7415 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R u74 Z511 74),Z5006,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1394,(R (R Z5664 u39 39) u103 103),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6484,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,Z7555,Z3209,Z3209⟩⟩,⟨⟨(R Z773 u80 80),Z5181,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3675,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z981,Z5245,Z981,Z981⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),Z6808,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4742,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,Z5466,Z1138,Z1138⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨Z2731,(R (R Z7297 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4878 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1261 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z6352,Z2045,Z2045⟩,⟨Z2999,(R (R Z7442 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z555,Z5061,Z555,Z555⟩,⟨Z1419,(R (R Z5703 u56 56) u120 120),Z1419,Z1419⟩,⟨(R (R u44 Z2268 44) u60 60),Z6556,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3337,Z7634,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3762,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z1000 20),(R (R Z5281 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1604,Z5958,Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6831,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z4777,Z282,Z282⟩,⟨Z1169,(R (R Z5490 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1845,(R (R Z6234 u16 16) u80 80),Z1845,Z1845⟩,⟨(R Z2783 u120 120),Z7327,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4915,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6396,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,(R (R Z7465 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u74 Z594 74),Z5114,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1460 u84 84),(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7694,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1735 u33 33),Z5996,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,(R (R Z4818 u39 39) u103 103),Z298,Z298⟩,⟨Z1193,Z5525,Z1193,Z1193⟩,⟨(R (R Z1894 u33 33) u39 39),Z6280,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z499 74),Z4977,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1369,(R (R Z5630 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7507,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u74 Z714 74),Z5163,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u93 Z1493 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3528⟩⟩,⟨⟨⟨Z178,Z3874,Z178,Z178⟩,⟨Z1116,Z5442,Z1116,Z1116⟩,⟨(R (R Z1787 u33 33) u39 39),Z6052,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4849,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1213 20),Z5546,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1961,(R (R Z6312 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2970 u60 60),(R (R Z7421 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z522,(R (R Z5021 u39 39) u103 103),Z522,Z522⟩,⟨Z1401,(R (R Z5672 u39 39) u103 103),Z1401,Z1401⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 Z3242 128),Z7570,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u20 Z894 20),Z5208,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1509 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5250 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5837 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,(R (R Z4747 u56 56) u120 120),Z247,Z247⟩,⟨Z1143,(R (R Z5473 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u44 Z1826 44),Z6124,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2751,(R (R Z7302 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z385,(R (R Z4885 u56 56) u120 120),Z385,Z385⟩,⟨(R u93 Z1292 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u56 56),Z6360,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3018,(R (R Z7448 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z559,Z5066,Z559,Z559⟩,⟨(R u20 Z1427 20),Z5710,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5972 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6839,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z4800,Z286,Z286⟩,⟨Z1177,Z5497,Z1177,Z1177⟩,⟨Z1851,Z6242,Z1851,Z1851⟩,⟨Z2787,Z7335,Z2787,Z2787⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4929 u39 39) u103 103),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1343 74),Z5606,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2122 109),Z6408,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7481 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5125,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,Z7720,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1751,Z6008,Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z4825,Z308,Z308⟩,⟨Z1197,Z5531,Z1197,Z1197⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6293 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4990,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1381,(R (R Z5639 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2199 44),Z6458,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3158,Z7517,Z3158,Z3158⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),Z5772,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6767,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3564⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1122,Z5447,Z1122,Z1122⟩,⟨Z1799,Z6064,Z1799,Z1799⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7073 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4855 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1230,Z5553,Z1230,Z1230⟩,⟨Z1966,(R (R Z6318 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u124 Z2976 124),(R (R Z7426 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z539,(R (R Z5029 u39 39) u103 103),Z539,Z539⟩,⟨Z1406,(R (R Z5680 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z6512,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3293 128),Z7579,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z926,Z5221,Z926,Z926⟩,⟨(R u93 Z1529 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3642,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u84 84),Z5234,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1535 93),(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u128 Z2469 128),Z6797,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R Z193 u84 84),Z3883,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1131,Z5457,Z1131,Z1131⟩,⟨(R (R Z1813 u97 97) u103 103),Z6086,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z7082,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R (R Z4864 u56 56) u120 120),Z359,Z359⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1973,(R (R Z6332 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u124 Z2986 124),(R (R Z7434 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z545,(R (R Z5038 u56 56) u120 120),Z545,Z545⟩,⟨Z1411,(R (R Z5686 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2255 44),Z6524,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7591,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3732,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z993 20),(R (R Z5264 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1582 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6820,Z2522,Z2522⟩⟩,⟨⟨Z267,Z4761,Z267,Z267⟩,⟨Z1148,Z5480,Z1148,Z1148⟩,⟨(R u44 Z1832 44),Z6146,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2770,Z7311,Z2770,Z2770⟩⟩,⟨⟨Z395,Z4903,Z395,Z395⟩,⟨Z1311,Z5592,Z1311,Z1311⟩,⟨(R (R Z2077 u103 103) u120 120),Z6378,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,(R (R Z5094 u39 39) u103 103),Z564,Z564⟩,⟨Z1445,Z5718,Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,Z7654,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1009 20),Z5297,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u128 Z1647 128),Z5982,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,(R (R Z4809 u56 56) u120 120),Z291,Z291⟩,⟨Z1183,Z5510,Z1183,Z1183⟩,⟨Z1863,Z6252,Z1863,Z1863⟩,⟨Z2831,Z7348,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4962 u56 56) u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1349 74),(R (R Z5613 u56 56) u120 120),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2150 44),Z6426,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7491,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5147,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6718,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,Z7742,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1101,Z5433,Z1101,Z1101⟩,⟨(R Z1759 u97 97),Z6020,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z4838,Z329,Z329⟩,⟨(R u20 Z1202 20),Z5536,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1943,(R (R Z6300 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2952,(R (R Z7412 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u74 Z508 74),Z5002,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1391,(R (R Z5659 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2232,Z6476,Z2232,Z2232⟩,⟨(R u128 Z3195 128),Z7537,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z768,Z5176,Z768,Z768⟩,⟨(R u29 Z1502 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6773,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u17 17),(R (R Z5239 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z6804,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,Z5463,Z1135,Z1135⟩,⟨Z1818,Z6108,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R (R Z4872 u56 56) u120 120),Z366,Z366⟩,⟨Z1254,(R (R Z5568 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2030,(R (R Z6342 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2990,(R (R Z7439 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z550,(R (R Z5052 u56 56) u120 120),Z550,Z550⟩,⟨(R u20 Z1415 20),Z5692,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2264 44),Z6540,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3320,Z7620,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R (R Z5273 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1593 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6827,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z4773,Z276,Z276⟩,⟨Z1158,(R (R Z5486 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u44 Z1836 44),Z6160,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,Z7320,Z2780,Z2780⟩⟩,⟨⟨Z402,Z4912,Z402,Z402⟩,⟨Z1329,Z5598,Z1329,Z1329⟩,⟨(R (R Z2081 u103 103) u120 120),Z6390,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3033 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u44 Z575 44),Z5106,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1452 124),(R (R Z5725 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7664,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1050 29),Z5305,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1723,Z5990,Z1723,Z1723⟩,⟨Z2575,Z6869,Z2575,Z2575⟩⟩,⟨⟨Z295,Z4814,Z295,Z295⟩,⟨Z1190,Z5520,Z1190,Z1190⟩,⟨(R Z1869 u108 108),Z6272,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7398 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z496 74),Z4972,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1355,(R (R Z5625 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u74 Z2180 74),Z6436,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7498,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z5157 u39 39) u103 103),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6734,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3512,Z7782,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R Z1763 u97 97),(R (R Z6044 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2613 113),Z6974,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,(R (R Z4845 u56 56) u120 120),Z340,Z340⟩,⟨(R u20 Z1207 20),Z5542,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1956,(R (R Z6306 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2965,(R (R Z7417 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z5008 u56 56) u120 120),Z512,Z512⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6486,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3232 u64 64),Z7567,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5188 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5794 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R (R Z983 u81 81) u84 84),Z5246,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5831 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6809,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4743 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z5467,Z1139,Z1139⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨Z2734,(R (R Z7298 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1281 93),Z5575,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6354,Z2048,Z2048⟩,⟨Z3011,(R (R Z7444 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z556,Z5062,Z556,Z556⟩,⟨(R u20 Z1421 20),(R (R Z5704 u56 56) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7635,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),Z5283,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,(R (R Z4780 u56 56) u120 120),Z283,Z283⟩,⟨Z1170,Z5492,Z1170,Z1170⟩,⟨Z1847,(R (R Z6236 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2784 u120 120),Z7329,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4917 u56 56) u120 120),Z406,Z406⟩,⟨(R u74 Z1336 74),Z5602,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u109 Z2115 109),Z6402,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R (R Z7466 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z599,(R (R Z5119 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1468 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6666,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5312,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u33 33),Z5998,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2579 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z299,Z4821,Z299,Z299⟩,⟨Z1194,Z5526,Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z6284,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2907 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 Z500 74),Z4980,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1370,(R (R Z5631 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u44 Z2192 44),Z6450,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7512,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z5164,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3531⟩⟩,⟨⟨⟨Z180,Z3875,Z180,Z180⟩,⟨Z1117,Z5444,Z1117,Z1117⟩,⟨(R (R Z1788 u33 33) u39 39),Z6054,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4850,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1215,(R (R Z5547 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2972 u60 60),(R (R Z7423 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z524,(R (R Z5025 u56 56) u120 120),Z524,Z524⟩,⟨Z1402,Z5673,Z1402,Z1402⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u128 Z3246 128),Z7572,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z900,Z5211,Z900,Z900⟩,⟨(R u29 Z1510 29),Z5800,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u81 81),(R (R Z5254 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1568 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6815,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z4750,Z249,Z249⟩,⟨Z1144,Z5474,Z1144,Z1144⟩,⟨(R u44 Z1827 44),Z6126,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2754,(R (R Z7303 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨(R u93 Z1293 93),Z5586,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6362,Z2067,Z2067⟩,⟨(R Z3022 u60 60),(R (R Z7449 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z560,(R (R Z5069 u56 56) u120 120),Z560,Z560⟩,⟨(R u20 Z1430 20),Z5711,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z7643,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),(R (R Z5290 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5974,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6840,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z4801,Z287,Z287⟩,⟨Z1179,(R (R Z5504 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨Z2802,Z7341,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4933 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5607,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6412,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3080 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5131,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5736,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7733,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),Z5426,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1752,Z6012,Z1752,Z1752⟩,⟨(R u49 Z2589 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4827,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1198,Z5532,Z1198,Z1198⟩,⟨Z1924,(R (R Z6294 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z504 74),Z4991,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1383,(R (R Z5648 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2209,Z6460,Z2209,Z2209⟩,⟨(R Z3180 u64 64),Z7519,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5170 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z5773,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6768,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩⟩,⟨⟨⟨Z189,Z3879,Z189,Z189⟩,⟨Z1124,Z5448,Z1124,Z1124⟩,⟨Z1800,Z6068,Z1800,Z1800⟩,⟨(R u124 Z2662 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z4857,Z353,Z353⟩,⟨Z1235,(R (R Z5555 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1967,(R (R Z6320 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2979,(R (R Z7428 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z541,(R (R Z5030 u39 39) u103 103),Z541,Z541⟩,⟨Z1407,(R (R Z5681 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u44 Z2247 44),Z6516,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7580,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z927,Z5224,Z927,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6793,Z2435,Z2435⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36747 ok36747)
